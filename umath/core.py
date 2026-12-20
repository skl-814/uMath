import random
import string

from . import stdops
from .memoize import Memoize


def collect(exp, fn):
    rv = set()

    def _collect(exp):
        if fn(exp):
            rv.add(exp)
        return exp

    exp.walk(_collect)
    return rv


def _replace_one(expr, match, repl):
    vals = WildResults()
    if expr.match(match, vals):
        expr = repl.substitute({wilds(w): vals[w] for w in vals})

    if len(expr) > 1:
        return expr[0](*[_replace_one(x, match, repl) for x in expr.args])
    else:
        return expr


def replace(expr, d, repeat=True):
    while True:
        old_expr = expr
        for k in d:
            expr = _replace_one(expr, k, d[k])

        if old_expr == expr or not repeat:
            return expr


class _Symbolic:
    name: str
    args: tuple
    kargs: dict

    def match(self, other, valuestore=None):
        '''
    matches against a pattern, use wilds() to generate wilds
  
    Example:
      a,b = wilds('a b')
      val = WildsResults()
      
      if exp.match(a(b + 4), val):
        print val.a
        print val.b
    '''
        from . import match
        return match.match(self, other, valuestore)

    def __new__(cls):
        return object.__new__(cls)

    def __hash__(self):
        return hash(self.name)

    def simplify(self):
        from . import simplify
        return simplify.simplify(self)

    def walk(self, *fns):
        if len(fns) > 1:
            def _(exp):
                for f in fns:
                    exp = f(exp)
                return exp

            return self.walk(_)

        if not fns:
            raise ValueError('walk() requires at least one function')

        exp = self
        fn = fns[0]
        if len(exp) == 1:
            oldexp = exp
            exp = fn(exp)
            while exp != oldexp:
                oldexp = exp
                exp = fn(exp)

        else:
            args = [x.walk(fn) for x in exp.args]
            exp = fn(fn(exp[0])(*args))

        return exp

    def _dump(self):
        return {
            'name': self.name,
            'id': id(self)
        }

    def __contains__(self, exp):
        found = False

        def _(_exp):
            nonlocal found
            if _exp.match(exp):
                found = True
            return _exp

        self.walk(_)

        return found

    def substitute(self, subs):
        '''
    takes a dictionary of substitutions
    returns itself with substitutions made
    '''
        if self in subs:
            self = subs[self]

        return self

    def compile(self, *arguments):
        '''compiles a symbolic expression with arguments to a python function'''

        def _compiled_func(*args):
            assert len(args) == len(arguments)
            argdic = dict(zip(arguments, args))
            rv = self.substitute(argdic).simplify()
            return desymbolic(rv)

        return _compiled_func

    def __eq__(self, other):
        # return type(self) == type(other) and self.name == other.name
        return id(self) == id(other)

    def __ne__(self, other):
        return not self.__eq__(other)

    def __getitem__(self, num):
        if num == 0:
            return self

        raise IndexError("Invalid index")

    def __len__(self):
        return 1

    def __call__(self, *args):
        return Fn(self, *args)

    # comparison operations notice we don't override __eq__
    def __gt__(self, obj):
        return Fn.GreaterThan(self, obj)

    def __ge__(self, obj):
        return Fn.GreaterThanEq(self, obj)

    def __lt__(self, obj):
        return Fn.LessThan(self, obj)

    def __le__(self, obj):
        return Fn.LessThanEq(self, obj)

    # arithmetic overrides
    def __mul__(self, other):
        return Fn.Mul(self, other)

    def __pow__(self, other):
        return Fn.Pow(self, other)

    def __rpow__(self, other):
        return Fn.Pow(other, self)

    def __truediv__(self, other):
        return Fn.Div(self, other)

    def __add__(self, other):
        return Fn.Add(self, other)

    def __sub__(self, other):
        return Fn.Sub(self, other)

    def __or__(self, other):
        return Fn.BitOr(self, other)

    def __and__(self, other):
        return Fn.BitAnd(self, other)

    def __xor__(self, other):
        return Fn.BitXor(self, other)

    def __rmul__(self, other):
        return Fn.Mul(other, self)

    def __rtruediv__(self, other):
        return Fn.Div(other, self)

    def __radd__(self, other):
        return Fn.Add(other, self)

    def __rsub__(self, other):
        return Fn.Sub(other, self)

    def __ror__(self, other):
        return Fn.BitOr(other, self)

    def __rand__(self, other):
        return Fn.BitAnd(other, self)

    def __rxor__(self, other):
        return Fn.BitXor(other, self)

    def __rshift__(self, other):
        return Fn.RShift(self, other)

    def __lshift__(self, other):
        return Fn.LShift(self, other)

    def __rrshift__(self, other):
        return Fn.RShift(other, self)

    def __rlshift__(self, other):
        return Fn.LShift(other, self)

    def __neg__(self):
        return self * -1


class _KnownValue(_Symbolic):
    def value(self):
        raise NotImplementedError('not implemented')


class Boolean(_KnownValue):
    boolean: bool

    @Memoize
    def __new__(cls, b):
        self = _KnownValue.__new__(cls)
        self.name = str(b)
        self.boolean = b
        return self

    def value(self):
        return bool(self.boolean)

    def __str__(self):
        return str(self.boolean)

    def __repr__(self):
        return str(self)

    def __eq__(self, other):
        if isinstance(other, Boolean):
            return bool(self.boolean) == bool(other.boolean)
        elif isinstance(other, _Symbolic):
            return other.__eq__(self)
        else:
            return bool(self.boolean) == other


class Number(_KnownValue):
    FFORMAT = str
    n: float

    @Memoize
    def __new__(cls, n):
        n = float(n)
        self = _KnownValue.__new__(cls)
        self.name = str(n)
        self.n = n
        return self

    def __hash__(self):
        return hash(self.name)

    @property
    def is_integer(self):
        return self.n.is_integer()

    def value(self):
        return self.n

    def __eq__(self, other):
        if isinstance(other, Number):
            return self.n == other.n
        elif isinstance(other, _Symbolic):
            return other.__eq__(self)
        else:
            return self.n == other

    def __ne__(self, other):
        if isinstance(other, _Symbolic):
            return super().__ne__(other)
        else:
            return self.n != other

    def __str__(self):
        return Number.FFORMAT(self.n)

    def __repr__(self):
        return str(self)


class WildResults:
    def __init__(self):
        self._hash = {}

    def clear(self):
        self._hash.clear()

    def __setitem__(self, idx, val):
        self._hash[idx] = val

    def __contains__(self, idx):
        return idx in self._hash

    def __getitem__(self, idx):
        return self._hash[idx]

    def __getattr__(self, idx):
        return self[idx]

    def __iter__(self):
        return iter(self._hash)

    def __str__(self):
        return str(self._hash)

    def __repr__(self):
        return str(self)

    def __len__(self):
        return len(self._hash)


class Wild(_Symbolic):
    '''
  wilds will be equal to anything, and are used for pattern matching
  '''

    @Memoize
    def __new__(cls, name, **kargs):
        self = _Symbolic.__new__(cls)
        self.name = name
        self.kargs = kargs
        return self

    def __str__(self):
        return self.name

    def __repr__(self):
        return str(self)

    def __call__(self, *args):
        return Fn(self, *args)

    def _dump(self):
        return {
            'type': type(self),
            'name': self.name,
            'kargs': self.kargs,
            'id': id(self)
        }


class Symbol(_Symbolic):
    '''
  symbols with the same name and kargs will be equal
  (and in fact are guaranteed to be the same instance)
  '''
    is_integer: bool
    is_bitvector: int
    is_bool: bool

    @Memoize
    def __new__(cls, name, **kargs):
        self = Wild.__new__(cls, name)
        self.name = name
        self.kargs = kargs
        self.is_integer = False  # set to true to force domain to integers
        self.is_bitvector = 0  # set to the size of the bitvector if it is a bitvector
        self.is_bool = False  # set to true if the symbol represents a boolean value
        return self

    def __str__(self):
        return self.name

    def __repr__(self):
        return str(self)

    def __call__(self, *args):
        return Fn(self, *args)

    def _dump(self):
        return {
            'type': type(self),
            'name': self.name,
            'kargs': self.kargs,
            'id': id(self)
        }


def cmp_to_key(mycmp):
    'Convert a cmp= function into a key= function'

    class K:
        def __init__(self, obj):
            self.obj = obj

        def __lt__(self, other):
            return mycmp(self.obj, other.obj) < 0

        def __gt__(self, other):
            return mycmp(self.obj, other.obj) > 0

        def __eq__(self, other):
            return mycmp(self.obj, other.obj) == 0

        def __le__(self, other):
            return mycmp(self.obj, other.obj) <= 0

        def __ge__(self, other):
            return mycmp(self.obj, other.obj) >= 0

        def __ne__(self, other):
            return mycmp(self.obj, other.obj) != 0

    return K


class Fn(_Symbolic):
    fn: _Symbolic
    orig_kargs: dict
    orig_args: tuple

    @Memoize
    def __new__(cls, fn, *args):
        '''
    arguments: Function, *arguments, **kargs
    valid keyword args:
      commutative (default False) - order of operands is unimportant
    '''

        if None in args:
            raise ValueError(f'NONE IN ARGS {fn} {args}')

        if not isinstance(fn, _Symbolic):
            fn = symbolic(fn)
            return Fn.__new__(cls, fn, *args)

        if not all(isinstance(arg, _Symbolic) for arg in args):
            args = tuple(map(symbolic, args))
            return Fn.__new__(cls, fn, *args)

        self = _Symbolic.__new__(cls)
        self.kargs = fn.kargs
        self.name = fn.name
        self.fn = fn
        self.args = args

        # import simplify
        # rv = simplify.simplify(self)

        return self

    def _dump(self):
        return {
            'id': id(self),
            'name': self.name,
            'fn': self.fn._dump(),
            'kargs': self.kargs,
            'args': [x._dump() for x in self.args],
            'orig kargs': self.orig_kargs,
            'orig args': [x._dump() for x in self.orig_args]
        }

    def __call__(self, *args):
        return Fn(self, *args)

    def has(self, x):
        return self.__contains__(x)

    def is_Symbols(self):
        return isinstance(self, _Symbolic)

    def substitute(self, subs):
        args = [x.substitute(subs) for x in self.args]
        newfn = self.fn.substitute(subs)
        self = Fn(newfn, *args)

        if self in subs:
            self = subs[self]

        return self

    def recursive_substitute(self, subs):
        y = self
        while True:
            x = y.substitute(subs)
            if x == y:
                return x
            y = x

    def __getitem__(self, n):
        if n == 0:
            return self.fn

        return self.args[n - 1]

    def __len__(self):
        return len(self.args) + 1

    def _get_assoc_arguments(self):
        from . import simplify
        rv = []

        args = list(self.args)

        def _(a, b):
            a_is_same = isinstance(a, Fn) and a.fn == self.fn
            b_is_same = isinstance(b, Fn) and b.fn == self.fn
            if a_is_same and not b_is_same:
                return -1

            if b_is_same and not a_is_same:
                return 1

            return simplify._order(a, b)

        args.sort(key=cmp_to_key(_))

        for arg in args:
            if isinstance(arg, Fn) and arg.fn == self.fn:
                rv.extend(arg._get_assoc_arguments())
            else:
                rv.append(arg)

        return rv

    @staticmethod
    def LessThan(lhs, rhs):
        return Fn(stdops.LessThan, lhs, rhs)

    @staticmethod
    def GreaterThan(lhs, rhs):
        return Fn(stdops.GreaterThan, lhs, rhs)

    @staticmethod
    def LessThanEq(lhs, rhs):
        return Fn(stdops.LessThanEq, lhs, rhs)

    @staticmethod
    def GreaterThanEq(lhs, rhs):
        return Fn(stdops.GreaterThanEq, lhs, rhs)

    @staticmethod
    def Add(lhs, rhs):
        return Fn(stdops.Add, lhs, rhs)

    @staticmethod
    def Sub(lhs, rhs):
        return Fn(stdops.Sub, lhs, rhs)

    @staticmethod
    def Div(lhs, rhs):
        return Fn(stdops.Div, lhs, rhs)

    @staticmethod
    def Mul(lhs, rhs):
        return Fn(stdops.Mul, lhs, rhs)

    @staticmethod
    def Pow(lhs, rhs):
        return Fn(stdops.Pow, lhs, rhs)

    @staticmethod
    def RShift(lhs, rhs):
        return Fn(stdops.RShift, lhs, rhs)

    @staticmethod
    def LShift(lhs, rhs):
        return Fn(stdops.LShift, lhs, rhs)

    @staticmethod
    def BitAnd(lhs, rhs):
        return Fn(stdops.BitAnd, lhs, rhs)

    @staticmethod
    def BitOr(lhs, rhs):
        return Fn(stdops.BitOr, lhs, rhs)

    @staticmethod
    def BitXor(lhs, rhs):
        return Fn(stdops.BitXor, lhs, rhs)

    def __str__(self):
        if isinstance(self.fn, Symbol) and not self.name[0].isalpha() and len(self.args) == 2:
            return f'({self.args[0]} {self.name} {self.args[1]})'

        return f"{self.fn}({','.join(map(str, self.args))})"

    def __repr__(self):
        return str(self)


def symbols(symstr=None, **kargs):
    '''
  takes a string of symbols seperated by whitespace
  returns a tuple of symbols
  '''
    if symstr is None:
        syms = [''.join(random.choice(string.ascii_lowercase) for _ in range(12))]
    else:
        syms = symstr.split(' ')

    if len(syms) == 1:
        return Symbol(syms[0], **kargs)

    return tuple(Symbol(sym, **kargs) for sym in syms)


def wilds(symstr, **kargs):
    '''
  wilds should match anything
  '''
    syms = symstr.split(' ')
    if len(syms) == 1:
        return Wild(syms[0], **kargs)

    return tuple(Wild(sym, **kargs) for sym in syms)


def wild(name=None, **kargs):
    if name is None:
        name = ''.join(random.choice('abcde') for _ in range(12))
    return Wild(name, **kargs)


def symbolic(obj, **kargs):
    '''
  makes the symbolic version of an object
  '''
    if isinstance(obj, bool):
        return Boolean(obj, **kargs)
    if isinstance(obj, (int, float)):
        return Number(obj, **kargs)
    if isinstance(obj, str):
        return Symbol(obj, **kargs)
    if isinstance(obj, _Symbolic):
        return obj
    msg = f"Unknown type ({type(obj)}) {obj} passed to symbolic"
    raise TypeError(msg)


def desymbolic(s):
    '''
  returns a numeric version of s
  '''

    if isinstance(s, (int, float)):
        return s

    s = s.simplify()
    if not isinstance(s, Number):
        raise TypeError('Only numbers can be passed to desymbolic')

    return s.value()
