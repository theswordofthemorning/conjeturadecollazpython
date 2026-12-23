"""Cadena mínima en la red de todos los encuentros hasta D.

Ejemplos
    python3 -IB control/CodexBDistancia.py 83103 27327 --plazo 17
    python3 -IB control/CodexBDistancia.py 327679 27
    python3 -IB control/CodexBDistancia.py 1889806600921947 5536542779631 --plazo 44

Una cota agotada da una pregunta abierta, nunca una separación.
"""
import argparse
from dataclasses import dataclass
from pathlib import Path
import runpy

R = runpy.run_path(str(Path(__file__).with_name("CodexBRelevos.py")))
T, W, M, entradas, ficha, traza = (R[k] for k in ("T", "W", "M", "entradas", "ficha", "traza"))


@dataclass(frozen=True)
class Enlace:
    x: int
    i: int
    y: int
    j: int
    z: int

    def comprueba(self, d):
        assert 0 <= self.i <= d and 0 <= self.j <= d
        assert self.x % M in W and self.y % M in W
        assert traza(self.x, self.i)[0] == self.z == traza(self.y, self.j)[0]

    def al_reves(self):
        return Enlace(self.y, self.j, self.x, self.i, self.z)


class Frente:
    """Un diccionario por extremo. El valor es (relevos pagados, fecha local)."""
    def __init__(self, x, d):
        if x <= 0 or x % M not in W:
            raise ValueError(f"{x} no pertenece a los 6800 padres")
        self.d = d
        self.ultimo = x
        self.inicio = x
        self.fin = x
        self.etapas = []
        self.vistos = {x: (0, 0)}
        self.cierre = ""
        self.agrega(0)

    def agrega(self, j):
        for i in range(j+1, self.d+1):
            self.fin = T(self.fin)
            if self.fin in self.vistos:
                self.cierre = "ciclo"
                return
            self.vistos[self.fin] = (len(self.etapas), i)

    def amplia(self):
        if self.cierre:
            return []
        # Si no se encuentra fecha menor que d, el viajero actual ya
        # ofrece d. No hay posibilidad de ganar otro paso.
        v = next(entradas(self.fin, 0, self.d-1), None) if self.d else None
        if v is None:
            self.cierre = "corte"
            return []
        j, w = v
        paso = Enlace(self.ultimo, self.d, w, j, self.fin)
        paso.comprueba(self.d)
        self.ultimo = w
        self.etapas.append(paso)
        previo = len(self.vistos)
        self.agrega(j)
        # Sólo hay que probar los puntos nuevos, sin volver a copiar el prefijo.
        n = len(self.vistos)-previo
        recientes = iter(reversed(self.vistos))
        return [next(recientes) for _ in range(n)]

    def llega(self, z):
        k, j = self.vistos[z]
        return self.etapas[:k], self.etapas[k-1].y if k else self.inicio, j


@dataclass
class Resultado:
    estado: str
    pasos: list
    puntos: tuple
    cierres: tuple


def busca(x, y, d=45, limite=32):
    """No enumera vecinos. Coste i+j+1 si el primer encuentro usa i y j relevos."""
    if d < 0 or limite < 0:
        raise ValueError("Los límites deben ser naturales")
    a, b = Frente(x, d), Frente(y, d)

    def termina(estado, pasos):
        return Resultado(estado, pasos, (len(a.vistos), len(b.vistos)), (a.cierre, b.cierre))

    if x == y:
        return termina("mínima", [])
    mejor = None

    def ofrece(z):
        nonlocal mejor
        if z in a.vistos and z in b.vistos:
            k, i = a.vistos[z]
            l, j = b.vistos[z]
            candidato = (k+l+1, i+j, z)
            if mejor is None or candidato < mejor:
                mejor = candidato

    for z in a.vistos:
        ofrece(z)
    for r in range(limite):
        if r:
            for frente in (a, b):
                for z in frente.amplia():
                    ofrece(z)
        if mejor is not None and mejor[0] <= r+1:
            # Todo punto aún sin ver costará como mínimo r+2.
            n, _, z = mejor
            izq, u, i = a.llega(z)
            der, v, j = b.llega(z)
            pasos = izq + [Enlace(u, i, v, j, z)] + [p.al_reves() for p in reversed(der)]
            assert len(pasos) == n
            actual = x
            for paso in pasos:
                paso.comprueba(d)
                assert paso.x == actual
                actual = paso.y
            assert actual == y
            return termina("mínima", pasos)
        if a.cierre and b.cierre and mejor is None:
            return termina("separados", [])
    return termina("sin cadena dentro de la cota", [])


def imprime(x, y, d=45, limite=32):
    r = busca(x, y, d, limite)
    print(f"D = {d}, hasta {limite} enlaces. De {ficha(x)} a {ficha(y)}")
    if r.estado == "mínima":
        print("Distancia exacta", len(r.pasos))
        for a in r.pasos:
            print(f"  {a.x} [{a.i}] -> {a.z} <- [{a.j}] {a.y}")
    else:
        print(r.estado)
    print("Puntos distintos vistos por extremo", *r.puntos)
    if any(r.cierres):
        print("Frenos", *(t or "abierto" for t in r.cierres))
    return r


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("x", type=int)
    p.add_argument("y", type=int)
    p.add_argument("--plazo", type=int, default=45)
    p.add_argument("--enlaces", type=int, default=32)
    a = p.parse_args()
    if not 0 <= a.plazo <= 46 or a.enlaces < 0:
        p.error("Se admiten plazos de 0 a 46 y cotas no negativas de enlaces")
    try:
        imprime(a.x, a.y, a.plazo, a.enlaces)
    except ValueError as e:
        p.error(str(e))


if __name__ == "__main__":
    main()
