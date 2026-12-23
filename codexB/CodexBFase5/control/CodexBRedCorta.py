"""Mínimo en la equivalencia generada por las piezas de 14 y 28.

Un descarte da un compañero de Collatz estrictamente menor y dos
subfamilias explícitas. Un mínimo lo es sólo bajo estas piezas.
Sin argumentos se reproducen los dos plazos y el período óptimo.
"""
import argparse
from dataclasses import dataclass
from pathlib import Path
import runpy
import sys

R = runpy.run_path(str(Path(__file__).with_name("CodexBCatorce.py")))
M, ORIGEN, V, Enlace, hacia_adelante, recuperar, construye, anteriores = (
    R[n] for n in ("M", "ORIGEN", "V", "Enlace", "hacia_adelante",
                   "recuperar", "construye", "anteriores"))
D = (1 << 98)*3**67
INDICES = (
    (159, 36448774075480265255605284602),
    (93951, 41726023140479683505691089516137955257),
)
BIT = (159, 180649445839113233214557957882)
TRITO = (93951, 21870795834809544407298549387272454291385)


@dataclass(frozen=True)
class Recta:
    r: int
    u: int
    b: int
    h: int

    @property
    def paso(self):
        return (1 << self.b)*3**self.h

    def en(self, n):
        return self.r + M*(self.u+self.paso*n)

    def fila(self, x):
        n, residuo = divmod(x-self.en(0), M*self.paso)
        if n < 0 or residuo:
            raise ValueError("El viajero queda fuera de esta subfamilia")
        return n


@dataclass(frozen=True)
class Descarte:
    origen: Recta
    menor: Recta
    comun: Recta
    ida: tuple
    vuelta: tuple

    def aplica(self, x):
        return self.menor.en(self.origen.fila(x))


def enlace(lista):
    return construye(lista) if lista else Enlace(0, 0, 0, 0)


def formula(x, y, z, ida, vuelta):
    """Combina dos filas por el viajero final de ambas."""
    f, g = enlace(ida), enlace(vuelta)
    a, c = max(g.h-f.h, 0), max(f.h-g.h, 0)
    mayor = max(f.v, g.v)
    i, p = divmod(mayor-f.v, 3**f.h)
    j, q = divmod(mayor-g.v, 3**g.h)
    assert p == q == 0
    X = Recta(x % M, f.u+(i << f.b), f.b, a)
    Y = Recta(y % M, g.u+(j << g.b), g.b, c)
    Z = Recta(z % M, mayor, 0, max(f.h, g.h))
    assert all(0 <= v.u < v.paso for v in (X, Y, Z))
    assert X.en(0) > Y.en(0) > 0 and X.paso > Y.paso
    n = X.fila(x)
    assert Y.en(n) == y and Z.en(n) == z
    return Descarte(X, Y, Z, tuple(ida), tuple(vuelta))


def candidatos(x):
    """R50. Busca los dos brazos del encuentro con sus plazos demostrados."""
    for i in range(8):
        h = hacia_adelante(x, 14*i)
        if h is None:
            continue
        z, ida = h
        for j in range(max(1, i-5), min(9, i+7)+1):
            if j == i or min(i, j) > 2:
                continue
            r = recuperar(V(z), 14*j)
            if r is not None and r[0] < x:
                yield formula(x, r[0], z, ida, r[1])


def elige(x):
    """La reducción de menor módulo entre los testigos encontrados."""
    if x <= 0 or x % M not in ORIGEN:
        raise ValueError("Se necesita un viajero positivo de los 6800 padres")
    u = x % (M*D)
    opciones = [c for c in candidatos(u) if c.origen.h <= 67]
    if not opciones:
        return None
    p = min(opciones, key=lambda c: (c.origen.paso, c.aplica(x)))
    assert D % p.origen.paso == 0 and p.aplica(x) < x
    return p


def reduce(x):
    while True:
        p = elige(x)
        if p is None:
            return x
        x = p.aplica(x)


def confirma(p, n):
    x, y, z = (r.en(n) for r in (p.origen, p.menor, p.comun))
    assert x > y
    for u, lista in ((x, p.ida), (y, p.vuelta)):
        f = enlace(lista)
        assert hacia_adelante(u, f.b) == (z, list(lista))
        assert recuperar(V(z), f.b) == (u, list(lista))
        v = V(u)
        for _ in range(f.b+f.h):
            v = V(v) if v % 2 else v//2
        assert v == V(z)
    return x, y, z


def muestra(x, limitar=False):
    p = elige(x)
    print("Viajero", x, "padre", x % M, "índice", x // M)
    if p is None:
        print("Mínimo en esta red de 14 y 28. Aquí sólo se evalúan los encuentros de esta red.")
        return
    n = p.origen.fila(x)
    x, y, z = confirma(p, n)
    print("Menor", y, "padre", y % M, "última V", V(z))
    print("Pasos T", enlace(p.ida).b, "y", enlace(p.vuelta).b, "fila", n)
    print("Desde el candidato", list(p.ida))
    print("Desde el menor", list(p.vuelta))
    for nombre, r in (("Candidato", p.origen), ("Menor", p.menor), ("Final", p.comun)):
        print(nombre, "padre", r.r, "índice", r.u, "+ 2^"+str(r.b), "* 3^"+str(r.h), "* n")
    if not limitar:
        print("Mínimo en la componente de la red", reduce(y))


def componente(z):
    """Control independiente de las dos componentes finitas mediante sus aristas."""
    assert not hacia_adelante(z, 14) and not hacia_adelante(z, 28)
    pendientes = [(z, 0)]
    visitados = {}
    while pendientes:
        t, d = pendientes.pop()
        assert t not in visitados
        visitados[t] = d
        for pasos, w in zip((14, 28), anteriores(t)):
            if w is not None:
                assert w < t
                pendientes.append((w, d+pasos))
    for t in visitados:
        assert reduce(t) == min(visitados)
    return visitados


def revisa():
    print("Período en el parámetro t", D)
    for (r, u), plazos in zip(INDICES, ((98, 28), (28, 126))):
        x = r+M*u
        p = elige(x)
        assert p is not None and (enlace(p.ida).b, enlace(p.vuelta).b) == plazos
        muestra(x)
        z = p.comun.en(p.origen.fila(x))
        rec = componente(z)
        assert rec[x] == plazos[0] and rec[p.aplica(x)] == plazos[1]
        print("Componente completa en orden inverso (pasos T, padre)",
              sorted((d, t % M) for t, d in rec.items()))
        assert [v for v in rec if v < x] == [p.aplica(x)]
        for n in (0, 1, 2, 37, 10**9):
            confirma(p, n)
    for (r, u), primo, esperados in ((BIT, 2, [93951, None]), (TRITO, 3, [327679, 524287, None])):
        for j, esperado in enumerate(esperados):
            t = u+j*(D//primo)
            x = r+M*t
            h = elige(x)
            assert (h.menor.r if h else None) == esperado
            print("Padre", r, "índice", t, "menor en padre" if h else "mínimo en la red",
                  esperado if h else "confirmado")
            for k in (1, 7, 127):
                assert elige(x+k*M*D) == h
            if h:
                for n in (0, 1, 13, h.origen.fila(x)):
                    confirma(h, n)
            else:
                assert not list(candidatos(x))
        muestra(r+M*u)
    # Contraste de lecturas y descarte por composición en cada padre.
    for r in R["PADRES"]:
        for t in (0, 1, 2):
            x = r+M*t
            assert (elige(x) is None) == (not list(candidatos(x)))
        e = R["R"]["enlace"](r, r)
        x, y = r+M*e.u, r+M*e.v
        assert x < y and reduce(x) == reduce(y)
    print("Contraste de los 6800 padres y de los 6800 enlaces de vuelta conforme")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group()
    g.add_argument("--entero", type=int)
    g.add_argument("--padre", type=int, nargs=2, metavar=("RESTO", "INDICE"))
    p.add_argument("--un-paso", action="store_true")
    a = p.parse_args()
    if not __debug__:
        p.error("Ejecutar sin -O para conservar las comprobaciones")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    try:
        if a.entero is not None:
            muestra(a.entero, a.un_paso)
        elif a.padre:
            r, t = a.padre
            if r not in ORIGEN or t < 0:
                p.error("Padre desconocido o índice negativo")
            muestra(r+M*t, a.un_paso)
        else:
            revisa()
    except ValueError as err:
        p.error(str(err))


if __name__ == "__main__":
    main()
