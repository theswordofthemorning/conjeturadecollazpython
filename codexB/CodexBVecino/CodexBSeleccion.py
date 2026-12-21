"""Codex B. Selección reproducible de relaciones para el retorno a fechas 50 a 68."""
import argparse
from collections import Counter
from functools import lru_cache
from pathlib import Path


def coordenadas(fila):
    p, q, d = fila[:3]
    def potencia(n):
        a = 0
        while 3**a < n:
            a += 1
        assert 3**a == n
        return a
    return potencia(p)-potencia(q), d


@lru_cache(maxsize=None)
def avanzar(a, d, i):
    b = (i+d) % 2
    c = a+b-i
    r = 3**(i+max(c, 0)-max(a, 0))*d + 3**max(-c, 0)*b - 3**max(c, 0)*i
    assert r % 2 == 0
    return c, r//2


def hijos(estado, alto, ancho):
    a, d, signo = estado
    for i in (0, 1):
        if signo == 1 and i == 0:
            continue
        nuevo = (2 if i else 1) if signo == 2 else 0
        c, v = avanzar(a, d, i)
        if abs(c) <= alto and abs(v) <= ancho:
            yield (c, v, nuevo), 2+i


def prioridad(alto, ancho):
    # Sólo para elegir relaciones. Pesos auxiliares enteros 2 y 3.
    # Se puntúan citas a partir de 50, porque F4-221 ya llega a 49.
    capas = [{(-1, -2, 2): 1}]
    for _ in range(16, 68):
        sig = Counter()
        for estado, masa in capas[-1].items():
            for k, peso in hijos(estado, alto, ancho):
                if k[:2] != (0, 0):
                    sig[k] += masa*peso
        capas.append(sig)
    puntos = Counter()
    cola = {}
    for j in range(67, 15, -1):
        nueva = {}
        for k, masa in capas[j-16].items():
            total = 0
            for v, peso in hijos(k, alto, ancho):
                if v[:2] == (0, 0):
                    if j >= 49:
                        total += peso*5**(67-j)
                else:
                    total += peso*cola.get(v, 0)
            if total:
                nueva[k] = total
                puntos[k[:2]] += masa*total
        cola = nueva
    return sorted(puntos, key=lambda z: (-puntos[z], z))


def aristas(antes, limite, alto, ancho):
    datos = antes.read_text().splitlines()
    base = [list(map(int, v.split())) for v in datos[1:]]
    assert len(base) == int(datos[0]) == 92
    elegidos = list(map(coordenadas, base[2:]))
    assert len(set(elegidos)) == 90 and elegidos[0] == (-1, -2)
    if limite > len(elegidos):
        previos = set(elegidos)
        elegidos.extend(k for k in prioridad(alto, ancho) if k not in previos)
    elegidos = elegidos[:limite]
    assert len(elegidos) == limite
    indice = {k: i for i, k in enumerate(elegidos, 2)}
    indice[0, 0] = 1
    finales = base[:2]
    for a, d in elegidos:
        fila = [3**max(a, 0), 3**max(-a, 0), d]
        fila.extend(indice.get(avanzar(a, d, i), 0) for i in (0, 1))
        finales.append(fila)
    for anterior, actual in zip(base, finales):
        assert anterior[:3] == actual[:3]
        assert all(not x or x == y for x, y in zip(anterior[3:], actual[3:]))
    for i, (p, q, d, u, v) in enumerate(finales):
        assert p % 2 == 1 and q % 2 == 1
        for bit, hijo in enumerate((u, v)):
            if hijo:
                P, Q, D = finales[hijo][:3]
                b = (bit+d) % 2
                assert Q*3**b*p == q*P*3**bit
                assert Q*(3**b*d+q*b) == q*(P*bit+2*D)
    return finales


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--base", type=Path, required=True)
    opciones.add_argument("--estados", type=int, required=True)
    opciones.add_argument("--alto", type=int, default=7)
    opciones.add_argument("--ancho", type=int, default=512)
    op = opciones.parse_args()
    if not __debug__ or not (90 <= op.estados <= 1500 and op.alto >= 1 and op.ancho > 0):
        opciones.error("Cantidad de estados o parámetros inválidos")
    arcos = aristas(op.base, op.estados, op.alto, op.ancho)
    print(len(arcos))
    for fila in arcos:
        print(*fila)
