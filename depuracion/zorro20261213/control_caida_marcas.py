"""Intervalos racionales para la optimización con λ=3/25."""
import argparse
from fractions import Fraction
from functools import lru_cache

from control_regreso_total import exigir


def techo(x):
    return -((-x.numerator)//x.denominator)


def redondear(x, superior):
    y = x*ESCALA
    return Fraction(techo(y) if superior else y.numerator//y.denominator, ESCALA)


class Intervalo:
    def __init__(self, a, b=None):
        self.a = redondear(Fraction(a), False)
        self.b = redondear(Fraction(a if b is None else b), True)
        exigir(self.a <= self.b, (a, b))

    def __neg__(self):
        return Intervalo(-self.b, -self.a)

    def __add__(self, otro):
        t = intervalo(otro)
        return Intervalo(self.a+t.a, self.b+t.b)

    __radd__ = __add__

    def __sub__(self, otro):
        return self+(-intervalo(otro))

    def __rsub__(self, otro):
        return -self+otro

    def __mul__(self, otro):
        t = intervalo(otro)
        valores = [x*y for x in (self.a, self.b) for y in (t.a, t.b)]
        return Intervalo(min(valores), max(valores))

    __rmul__ = __mul__

    def __truediv__(self, otro):
        t = intervalo(otro)
        exigir(t.a > 0, t.a)
        return self*Intervalo(1/t.b, 1/t.a)

    def __rtruediv__(self, otro):
        return intervalo(otro)/self


def intervalo(x):
    return x if isinstance(x, Intervalo) else Intervalo(x)


@lru_cache(maxsize=None)
def log_positivo(x):
    exigir(1 <= x <= 2, x)
    z = (x-1)/(x+1)
    suma = sum(z**(2*i+1)/(2*i+1) for i in range(TERMINOS))
    resto = z**(2*TERMINOS+1)/((2*TERMINOS+1)*(1-z*z))
    return 2*suma, 2*(suma+resto)


def log_punto(x):
    exigir(x > 0, x)
    j = 0
    while x < 1:
        x *= 2
        j -= 1
    while x > 2:
        x /= 2
        j += 1
    a, b = log_positivo(x)
    c, d = log_positivo(Fraction(2))
    return Intervalo(j+a/d, j+b/c)


def log2(x):
    t = intervalo(x)
    return Intervalo(log_punto(t.a).a, log_punto(t.b).b)


def entropia(u):
    return -(u*log2(u)+(1-u)*log2(1-u))


def mostrar(nombre, x):
    def decimal(r):
        n = int(abs(r)*ESCALA)
        parte, resto = divmod(n, ESCALA)
        return ("-" if r < 0 else "")+str(parte)+"."+str(resto).zfill(CIFRAS)
    print(nombre, decimal(x.a), decimal(x.b))


def certificar():
    p = 1/log2(3)
    beta = entropia(p)
    eta = 3*log2(3)/4-1
    d = 1-log2(3)/2
    limite = (1+(1/beta-1)/d)/(1/eta+(1+1/beta)/d)
    mostrar("β", beta)
    mostrar("λ₀", limite)
    exigir(Fraction("0.08254325") < limite.a <= limite.b < Fraction("0.08254326"), limite.b)
    lam = Intervalo("0.12")

    def c(u):
        return -p*log2(u)-(1-p)*log2(1-u)

    def evaluar(q, t):
        u = p*(1+lam/t)
        v = p*(1-(1+lam-q)/(1-t))
        exigir(Fraction(3, 4) < u.a and u.b < 1 and 0 < v.a and v.b < Fraction(1, 2), q.a)
        g = t*entropia(u)+(1-t)*entropia(v)
        return g-beta*q, c(u)-c(v), u, v

    q = Intervalo("0.8989310864", "0.8989310865")
    t = Intervalo("0.390259299", "0.390259300")
    exigir((lam/(log2(3)-1)).b < t.a < t.b < (q-lam).a, q.a)
    exigir((lam/eta+(1+lam-q)/d).a > 1, q.b)
    abajo, _, _, _ = evaluar(Intervalo(q.a), Intervalo("0.390259299598"))
    arriba, derivada, _, _ = evaluar(Intervalo(q.b), Intervalo("0.390259299694"))
    error = max(abs(derivada.a), abs(derivada.b))
    mostrar("cota inferior F(q₋)−βq₋", abajo)
    mostrar("cota superior F(q₊)−βq₊", arriba+error)
    exigir(abajo.a > 0 and arriba.b+error < 0, (abajo.a, arriba.b+error))
    izquierda = evaluar(q, Intervalo(t.a))[1]
    derecha = evaluar(q, Intervalo(t.b))[1]
    mostrar("G' a la izquierda", izquierda)
    mostrar("G' a la derecha", derecha)
    exigir(izquierda.a > 0 and derecha.b < 0, (izquierda.a, derecha.b))
    _, _, u, v = evaluar(q, t)
    theta = p*log2((1-v)/v)
    f = beta*q
    delta = (1+lam)*beta-f
    s = 1/(beta-theta)
    exponente = s*theta-Fraction(1, 2)
    for nombre, x in zip(("q", "t", "u", "v", "θ", "F", "δ", "s", "ρ", "3/2+ρ"),
                         (q, t, u, v, theta, f, delta, s, exponente, Fraction(3, 2)+exponente)):
        mostrar(nombre, x)
    exigir((2*q-1-lam).b < f.a and theta.b < beta.a, q.a)
    exigir(Fraction("0.85394455") < f.a <= f.b < Fraction("0.85394456"), f.a)
    exigir(Fraction("0.21000563") < delta.a <= delta.b < Fraction("0.21000564"), delta.a)
    exigir(Fraction("0.11244") < exponente.a <= exponente.b < Fraction("0.11245"), exponente.b)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cifras", type=int, required=True)
    parser.add_argument("--terminos", type=int, required=True)
    args = parser.parse_args()
    if args.cifras < 16 or args.terminos < 18:
        parser.error("Usar al menos 16 cifras y 18 términos")
    CIFRAS = args.cifras
    ESCALA = 10**CIFRAS
    TERMINOS = args.terminos
    certificar()
