"""R65–R66. Construye dos subfamilias con veredictos opuestos en el padre 31483.

--modulo Q elige el módulo del índice. --vueltas K pide al menos K
repeticiones comunes. --decimales D coincide en las D últimas cifras.
--radio R iguala los restos y la red ordenada hasta R enlaces.
--indice T ensaya la lectura directa de t en P_31483(t), que es parcial.
--detalle imprime las dos progresiones completas.
"""
import argparse
from dataclasses import dataclass
from math import lcm
from pathlib import Path
import runpy
import sys

C = runpy.run_path(str(Path(__file__).with_name("CodexBRedDieciseis.py")))
M, PADRES, traza = C["M"], set(C["PADRES"]), C["traza"]
N = 2*M
TRES = 3**11


def A(n):
    return 31483+N*n


def B(n):
    return 983143+N*n


def G(n):
    return 42553+3**13*n


def v2(t):
    if t <= 0:
        raise ValueError("La valoración requiere un positivo")
    return (t & -t).bit_length()-1


@dataclass(frozen=True)
class Repeticion:
    b: int
    h: int
    c: int
    d: int

    def clave(self, n):
        return self.c*n+self.d

    def avanza(self, n):
        """Agota todas las vueltas en una sola operación aritmética."""
        z = self.clave(n)
        k = v2(z)//self.b
        final = (z >> (self.b*k))*3**(self.h*k)
        m, resto = divmod(final-self.d, self.c)
        assert not resto and m >= 0 and self.clave(m) == final
        assert v2(self.clave(m)) < self.b
        return k, m

    def antes(self, k, bits, resto):
        """Clase que permite k vueltas y termina en 'resto' a 'bits'."""
        i = self.b*k
        q = 1 << bits
        z = self.clave(resto)*pow(3, -self.h*k, q) % q
        modulo = 1 << (bits+i)
        x = ((z << i)-self.d)*pow(self.c, -1, modulo) % modulo
        return bits+i, x


SUBE = Repeticion(17, 11, 46075, 1230)
BAJA = Repeticion(12, 7, 1909, 1591)


@dataclass(frozen=True)
class Lectura:
    estado: str
    k: int
    finalA: int
    l: int = 0
    finalB: int | None = None


def lee(t):
    if t < 0:
        raise ValueError("Se necesita un índice natural")
    if t % (2*TRES):
        return None
    n = t//2
    k, m = SUBE.avanza(n)
    z = G(m)
    if z % M not in PADRES:
        return Lectura("mínimo", k, A(m))
    if z % N == 983143:
        l, w = BAJA.avanza(z//N)
        estado = "descartado" if B(w) < A(n) else "pendiente"
        return Lectura(estado, k, A(m), l, B(w))
    return Lectura("pendiente", k, A(m))


@dataclass(frozen=True)
class Progresion:
    bits: int
    impar: int
    t: int

    @property
    def paso(self):
        return self.impar << self.bits

    def indice(self, i):
        return self.t+self.paso*i


def progresion(bits, c, impar):
    z = (c*pow(impar, -1, 1 << bits)) % (1 << bits)
    return Progresion(bits+1, impar, 2*impar*z)


def fabrica(q, minimo=0):
    if q <= 0 or minimo < 0:
        raise ValueError("Módulo positivo y umbral no negativo")
    a = v2(q)
    k = max(minimo, (a+16)//17)
    impar = lcm(TRES, q >> a)
    h, c = SUBE.antes(k, 17, 0)
    si = progresion(h, c, impar)
    b, r = BAJA.antes(3*(k+1), 0, 0)
    # En el cambio A(22106+2^17*t) se pasa a B(29876+3^11*t).
    u = (r-29876)*pow(TRES, -1, 1 << b) % (1 << b)
    f, d = SUBE.antes(k, b+17, 22106+(u << 17))
    no = progresion(f, d, impar)
    assert si.paso % q == no.paso % q == (si.t-no.t) % q == 0
    return k, si, no


def literal(t, p):
    """Reproduce con T cada una de las igualdades, sin los índices lineales."""
    x = z = A(t//2)
    for _ in range(p.k):
        y = traza(z, 17)[0]
        assert y > z and y % N == 31483
        z = y
    assert z == p.finalA
    y = traza(z, 17)[0]
    if p.estado == "mínimo":
        assert y % M not in PADRES
        return
    if y % N != 983143:
        assert p.estado == "pendiente"
        return
    assert y > z
    for _ in range(p.l):
        r, a = divmod(y//N, 4096)
        assert a == 645
        z = B(344+2187*r)
        assert traza(z, 5)[0] == traza(y, 17)[0]
        y = z
    assert y == p.finalB and (y < x) == (p.estado == "descartado")


def comprobar(q, minimo=0, indices=(0, 1, 17)):
    k, si, no = fabrica(q, minimo)
    for serie, estado in ((si, "mínimo"), (no, "descartado")):
        for i in indices:
            t = serie.indice(i)
            x = A(t//2)
            p = lee(t)
            assert t % q == si.t % q and p.k == k and p.estado == estado
            if p.finalB is not None:
                assert p.l >= 3*(k+1) and (p.finalB << (k+1)) < x
            literal(t, p)
            assert not C["vecinos"](x)
            assert C["RED"]["elige"](x) is None
    return k, si, no


def gemelas(q, radio, vueltas=0):
    """Iguala el perfil ordenado de R66, incluido el índice n=t/2."""
    if radio < 0:
        raise ValueError("Radio negativo")
    modulo = q << (17*radio)
    k, si, no = comprobar(modulo, vueltas, (0, 1))
    assert k >= radio
    assert (si.t-no.t) % (2*modulo) == si.paso % (2*modulo) == no.paso % (2*modulo) == 0
    for i, j in ((0, 0), (0, 1), (1, 0)):
        x, y = A(si.indice(i)//2), A(no.indice(j)//2)
        for l in range(radio+1):
            assert x % N == y % N == 31483
            assert (x-y) % (N*q) == 0
            assert x//N % TRES == y//N % TRES == (52923 if l else 0)
            if l < radio:
                u, v = traza(x, 17)[0], traza(y, 17)[0]
                assert u > x and v > y
                x, y = u, v
    return k, si, no


def mostrar(q, vueltas, detalle, decimales=None, radio=0):
    k, si, no = gemelas(q, radio, vueltas)
    if radio:
        print("Radio", radio, "viajeros del padre 31483 en cada tramo", radio+1)
    print("Padre 31483. Módulo del índice", q, "vueltas comunes", k)
    print("Resto común", si.t % q)
    for serie in (si, no):
        p = lee(serie.t)
        x = A(serie.t//2)
        print("Veredicto", p.estado, "índice de", len(str(serie.t)), "cifras")
        print("Paso del índice", serie.impar, "por 2 elevado a", serie.bits)
        if decimales:
            print("Últimas cifras del índice", str(serie.t % q).zfill(decimales))
        if detalle:
            print("t =", serie.t, "+", serie.paso, "por i")
            print("Viajero en i=0", x, "tras el ascenso", p.finalA)
        if p.finalB is not None:
            print("Descenso en i=0", p.l, "vueltas. Factor mayor que", 2**(k+1))
            if detalle:
                print("Compañero menor", p.finalB)


def controles():
    for x in (116731, 27327, 83103):
        assert x in PADRES
        a = {traza(x, i)[0] for i in range(18)}
        menores = sorted(y for y in PADRES if y < x and
                         any(traza(y, j)[0] in a for j in range(18)))
        assert menores == ([27327, 83103] if x == 116731 else [])
        print("Vecinos menores en 17 de", x, menores)
    assert 999 not in PADRES
    for q, vueltas in [(1, 0), (9, 3), (2**98*3**67, 0), (10**100, 0),
                       (101*2**389*3**23, 0), (2**17, 120)]:
        k, si, no = comprobar(q, vueltas)
        print("Módulo", q, "comunes", k, "bits en las dos progresiones", si.bits, no.bits)
    for q, radio in [(1, 1), (2**98*3**67, 17), (10**100, 100)]:
        k, si, no = gemelas(q, radio)
        print("Radio", radio, "vueltas", k, "bits", si.bits, no.bits)
    mostrar(10**100, 0, True, 100)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group()
    g.add_argument("--modulo", type=int)
    g.add_argument("--decimales", type=int)
    g.add_argument("--indice", type=int)
    p.add_argument("--vueltas", type=int)
    p.add_argument("--radio", type=int)
    p.add_argument("--detalle", action="store_true")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    a = p.parse_args()
    if not __debug__:
        p.error("Ejecutar sin -O")
    if (a.radio is not None and a.radio < 0 or
            a.vueltas is not None and a.vueltas < 0 or a.indice is not None and a.indice < 0 or
            a.decimales is not None and a.decimales <= 0 or a.modulo is not None and a.modulo <= 0):
        p.error("El módulo y las cifras han de ser positivos. El resto ha de ser no negativo")
    if a.indice is not None:
        if a.vueltas is not None or a.radio is not None:
            p.error("Las opciones de construcción no se aplican a un índice dado")
        v = lee(a.indice)
        if v is None:
            print("Fuera de la regla inicial. Se requiere un múltiplo de", 2*TRES)
            return
        print(v.estado, "subidas", v.k, "final del ascenso", v.finalA)
        if v.finalB is not None:
            print("Descensos", v.l, "destino", v.finalB)
        if a.detalle:
            literal(a.indice, v)
    elif a.modulo or a.decimales or a.vueltas is not None or a.radio is not None or a.detalle:
        q = 10**a.decimales if a.decimales else (a.modulo or 1)
        mostrar(q, a.vueltas or 0, a.detalle, a.decimales, a.radio or 0)
    else:
        controles()


if __name__ == "__main__":
    main()
