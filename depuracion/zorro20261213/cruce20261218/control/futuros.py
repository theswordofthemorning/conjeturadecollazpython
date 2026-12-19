"""Recorre T y reinserta cada vértice clásico que el atajo omite."""
from argparse import ArgumentParser
from csv import DictReader
from pathlib import Path


def clasica(x, tope):
    ruta = [x]
    while len(ruta) <= tope:
        impar = x % 2
        x = (3*x+1)//2 if impar else x//2
        if impar:
            ruta.append(2*x)
        ruta.append(x)
    return ruta[:tope+1]


def techos(y):
    longitud = max(1, y.bit_length())
    largo, resto = divmod(72283*longitud, 10000)
    corto = max(0, (longitud-1).bit_length()-1)
    return largo + bool(resto), corto


def pago(x, y):
    largo, corto = techos(y)
    ys = clasica(y, largo)
    xs = clasica(x, corto)
    paga = min(ys) if not set(xs).isdisjoint(ys) else 0
    if paga:
        assert paga <= y and paga <= max(xs)
    return paga


def contraste(tabla):
    casos = set()
    puntos = 0
    with tabla.open(encoding="utf-8") as f:
        for fila in DictReader(f):
            serie = list(map(int, fila.pop("valores").split()))
            x, m, r, n, masa, hallados, mayor = map(int, fila.values())
            assert (x, m, r) not in casos and n == 128
            casos.add((x, m, r))
            valores = [pago(x, m*i+r) for i in range(n)]
            assert serie == valores
            assert masa == sum(valores)
            assert hallados == sum(v > 0 for v in valores)
            assert mayor == max(valores)
            puntos += n
    assert casos == {(x, m, r) for x in (1, 2, 3, 7, 27, 212383)
                     for m, r in [(1, 0), (1, 1), (2, 1), (9, 7), (24, 19), (589824, 212383)]}
    print(f"filas_lean={len(casos)} lecturas={puntos}")


def bordes(maximo, pasos):
    for j in range(1, 20):
        for x in (2**j-1, 2**j, 2**j+1):
            a, b = techos(x)
            assert 10000*(a-1) < 72283*x.bit_length() <= 10000*a
            assert 2**b <= max(1, x.bit_length()-1) < 2**(b+1)
    assert pago(1, 0) == 0 and pago(1, 1) == 1
    # Los mínimos de horizonte finito se actualizan de derecha a izquierda.
    # Se contrasta la actualización si hay sucesor visible y la propiedad
    # de los intervalos entre dos mínimos consecutivos distintos.
    saltos = empates = 0
    for y in range(1, maximo+1):
        ys = clasica(y, pasos)
        minimo = ys[-1]
        for i in range(pasos-1, -1, -1):
            actual = ys[i]
            if actual < minimo:
                if pasos-i >= 2:
                    assert actual % 2
                    assert actual < minimo <= (3*actual+1)//2
                    if actual % 3:
                        assert minimo % 3
                    saltos += 1
            elif actual == minimo:
                assert actual in ys[i+1:]
                empates += 1
            minimo = min(minimo, actual)
        assert minimo == min(ys)
        for u, v in zip(ys, ys[1:]):
            assert v == (3*u+1 if u % 2 else u//2)
    print(f"origenes={maximo} pasos={pasos} saltos={saltos} empates={empates}")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--lean", type=Path, required=True)
    p.add_argument("--maximo", type=int, required=True)
    p.add_argument("--pasos", type=int, required=True)
    a = p.parse_args()
    assert a.maximo > 0 and a.pasos >= 2
    contraste(a.lean)
    bordes(a.maximo, a.pasos)
