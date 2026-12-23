"""Codex B. Reconstruye una pareja sin leer los dos enteros ni el valor de la V.

La entrada es una cita T^i(a)=T^j(b) con a≤b, más dos palabras
de paridades hasta la mayor de las dos fechas. Cero es par.
Ejecutar sin argumentos contrasta el catálogo de la red de 45.
"""
import argparse
import csv
from pathlib import Path


def traza(x, d):
    paridades = []
    for _ in range(d):
        p = x % 2
        paridades.append(str(p))
        x = (x*(1+2*p)+p)//2
    return "".join(paridades), x


def datos(palabra, fecha):
    """Residuo del origen y coeficientes de 2^fecha T^fecha(x) = P*x+C."""
    r = t = c = 0
    p = 1
    for k, s in enumerate(palabra):
        if s not in "01":
            raise ValueError("La palabra sólo admite ceros y unos")
        b = int(s)
        if t % 2 != b:
            r += 1 << k
            t += p
        t = ((1+2*b)*t+b)//2
        p *= 1+2*b
        c = (1+2*b)*c+(b << k)
        if k+1 == fecha:
            P, C = p, c
    return r, P if fecha else 1, C if fecha else 0


def recupera(i, j, izquierda, derecha):
    """Promesa de orden a≤b. Rechaza pendientes y pistas incompatibles."""
    d = max(i, j)
    if min(i, j) < 0 or len(izquierda) < d or len(derecha) < d:
        raise ValueError("Faltan pistas")
    r, P, C = datos(izquierda[:d], i)
    s, Q, E = datos(derecha[:d], j)
    h = (s-r) % (1 << d)
    den = (Q << i)-(P << j)
    if den <= 0:
        raise ValueError("No hay inversión respecto al orden declarado")
    a, resto = divmod((C << j)-((E+Q*h) << i), den)
    b = a+h
    z = traza(a, i)[1]
    if (resto or a <= 0 or h >= (1 << i) or z != traza(b, j)[1] or
            traza(a, len(izquierda))[0] != izquierda or
            traza(b, len(derecha))[0] != derecha):
        raise ValueError("Las pistas no se realizan en enteros positivos")
    return a, b, z


def catalogo():
    carpeta = Path(__file__).resolve().parents[1]/"evidencia"
    with (carpeta/"CodexBInversiones45.csv").open() as f:
        filas = [tuple(map(int, fila)) for fila in list(csv.reader(f))[1:]]
    distintos = bucles = futuros = 0
    pares = set()
    for a, b, i, j, _, _, _, _, z in filas:
        d = max(i, j)
        pa, pb = traza(a, d)[0], traza(b, d)[0]
        esperado = a, b, z
        assert recupera(i, j, pa, pb) == esperado
        pares.add((a, b))
        if a == b:
            bucles += 1
        else:
            distintos += 1
            if traza(a, 45)[1] > 2 and traza(b, 45)[1] > 2:
                futuros += 1
                print(f"Tiempos {i},{j}. Orden izquierda < derecha.")
                print(pa)
                print(pb)
                print(f"Recuperados {a}, {b}. Encuentro {z}. V clásica {2*z}.")
    print(f"Recuperados {distintos} contactos distintos y {bucles} autoencuentros.")
    print(f"Pares de orígenes {len(pares)}. Ambos fuera de 1,2 hasta 45 inclusive {futuros}.")
    # Control independiente en enteros pequeños, sin filtrar por padre ni por cola.
    hechos = fallos = 0
    entradas = {}
    for b in range(1, 257):
        for j in range(17):
            pb, z = traza(b, j)
            q = 3**pb.count("1")
            for a, i, p in entradas.get(z, []):
                if (q << i) <= (p << j):
                    continue
                d = max(i, j)
                pa, pv = traza(a, d)[0], traza(b, d)[0]
                assert recupera(i, j, pa, pv) == (a, b, z)
                hechos += 1
                try:
                    recupera(j, i, pv, pa)
                except ValueError:
                    fallos += 1
            entradas.setdefault(z, []).append((b, j, q))
    assert hechos == fallos > 0
    print(f"Control 1 a 256, fechas 0 a 16, orientación i anterior en la lista. "
          f"Recuperadas {hechos}, orientaciones contrarias descartadas {fallos}.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--leer", nargs=4, metavar=("I", "J", "IZQUIERDA", "DERECHA"))
    args = ap.parse_args()
    if args.leer:
        i, j, pa, pb = args.leer
        print(*recupera(int(i), int(j), pa, pb))
    else:
        catalogo()
