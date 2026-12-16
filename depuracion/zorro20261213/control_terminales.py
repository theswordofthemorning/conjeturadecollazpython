"""Control independiente de fechas, separación de potencias y dos relojes."""
import argparse
from collections import Counter
from functools import lru_cache
import json
from pathlib import Path

from contraste_huellas import ampliar
from control_quince_doble import exigir, t, valores


@lru_cache(None)
def hojas(a):
    if a == 1:
        return frozenset((1,))
    resultado = set()
    if a % 3 == 2:
        resultado.update(hojas((2*a-1)//3))
    if a % 4 == 1:
        resultado.update(hojas((3*a+1)//4))
    fin = a+1
    while not fin % 2:
        fin = 3*(fin//2)
    if not a % 2 or fin % 4 == 1:
        resultado.update(hojas(a//2))
    return frozenset(resultado or (a,))


def modelo(a):
    # Invertir el cambio z=5a+1 sin recorrer la recursión.
    z = 5*a+1
    if a % 2 == 0:
        return False
    j = ((z & -z).bit_length()-2)//3
    z = (z >> (3*j))*pow(3, j, 32)
    b = 13*(z-1) % 32
    return b in (11, 23, 27)


def contrastar(N):
    cuenta = Counter()
    for a in range(1, N+1):
        cambio = bool(hojas(t(a))-hojas(a))
        exigir(modelo(a) == cambio, a)
        if cambio:
            cuenta[a % 32] += 1
    exigir(hojas(41) == {27, 31}, 41)
    print("Cambios", N, sum(cuenta.values()), sorted(cuenta.items()))
    hojas.cache_clear()


def potencias():
    # Para un A dado sólo importa la mayor potencia de tres inferior a 2^A.
    inferior = 1
    for a in range(1, 4*383+10):
        dos = 2**a
        while 3*inferior < dos:
            inferior *= 3
        p = max(0, (a-9+3)//4)
        if p <= 4:
            exigir(2*inferior < 38*(dos-inferior), a)
        exigir(2*inferior <= (2**(max(5, p)+1)-2)*(dos-inferior), a)
    # Contraste con las dos potencias de dos que acotan cada potencia de tres.
    for b in range(3*383+5):
        tres = 3**b
        a = tres.bit_length()
        if a <= 4*383+9:
            p = max(0, (a-9+3)//4)
            limite = 38 if p <= 4 else 2**(p+1)-2
            exigir(2*tres <= limite*(2**a-tres), b)
    cortos = []
    for v in range(1, 201, 2):
        if v % 16 not in (9, 11):
            continue
        s, p = v, 0
        while s % 3 == 2:
            s, p = (2*s-1)//3, p+1
        if (v % 16 == 9 and p == 0) or s > 38 or p > 4:
            continue
        w = (9*v+(5 if v % 16 == 11 else 7))//8
        exigir(s not in hojas(w) and s not in ampliar({w}), (s, w))
        cortos.append((v, p, s, w))
    print("Separación p=0..383", cortos)


def literal(archivo):
    # Unión de todas las huellas, incluidas I y U, sin filtrar fechas.
    anteriores = {}
    pendientes = []
    H, J = 12, 17
    for k in range(8192):
        tablas = []
        for a in valores(k):
            fila = {}
            for j in range(J+1):
                for b in ampliar({a}):
                    fila.setdefault(b, j)
                a = t(a)
            tablas.append(fila)
        if k >= 4096:
            x, y = tablas
            a, b = primero(x, anteriores), primero(y, anteriores)
            c = primero(x, y)
            if not cubierto(a <= H, b <= H, c <= H):
                o = v = 255
                for j in range(J, H, -1):
                    if cubierto(apoyo(x, anteriores, j, H), apoyo(y, anteriores, j, H), c <= j):
                        o = j
                    if cubierto(apoyo(x, anteriores, H, j), apoyo(y, anteriores, H, j), c <= H):
                        v = j
                pendientes.append((k, a, b, c, o, v))
        for fila in tablas:
            for z, j in fila.items():
                anteriores[z] = min(j, anteriores.get(z, 255))
    exigir(pendientes == leer(archivo), archivo)
    print("Cotejo literal h=12", len(pendientes))


def primero(x, y):
    return min((max(i, y[z]) for z, i in x.items() if z in y), default=255)


def apoyo(x, y, H, J):
    return any(i <= H and y.get(z, 255) <= J for z, i in x.items())


def cubierto(x, y, c):
    return (x and y) or ((x or y) and c)


def leer(archivo):
    return [tuple(map(int, x.split())) for x in archivo.read_text(encoding="ascii").splitlines()]


def guardar(f, serie, h, j, total, a, b, c):
    fila = dict(serie=serie, fecha="2026-12-16", indice=h, plazo=j, total=total,
                formula=a, copa=b, ambas=c)
    print(json.dumps(fila, ensure_ascii=False, separators=(",", ":")), file=f)


def relojes(carpeta, salida, casos):
    with salida.open("w", encoding="utf-8", newline="\n") as f, casos.open("w", encoding="ascii", newline="\n") as g:
        for h, H, m in ((12, 12, 605), (16, 16, 6427), (20, 24, 52627), (21, 25, 97859)):
            datos = leer(carpeta/f"p{h}")
            exigir(len(datos) == m and len({r[0] for r in datos}) == m, h)
            for j in range(H+1, H+6):
                a = b = c = resueltos = 0
                for k, x, y, cruce, o, v in datos:
                    exigir(2**h <= k < 2**(h+1) and not cubierto(x <= H, y <= H, cruce <= H), k)
                    ambos = cubierto(x <= j, y <= j, cruce <= j)
                    exigir(ambos or min(o, v) > j, (k, j))
                    resueltos += ambos
                    a += o <= j
                    b += v <= j
                    c += max(o, v) <= j
                    if ambos and min(o, v) > j:
                        print(h, j, k, x, y, cruce, o, v, file=g)
                guardar(f, "relojes_terminales", h, j, m, a, b, c)
                guardar(f, "conjunto_terminales", h, j, m, a+b-c, resueltos, a+b-c)
                print(h, j, m, a-c, b-c, c, resueltos-a-b+c, m-resueltos, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("maximo", type=int)
    parser.add_argument("carpeta", type=Path)
    parser.add_argument("salida", type=Path)
    parser.add_argument("casos", type=Path)
    args = parser.parse_args()
    potencias()
    contrastar(args.maximo)
    literal(args.carpeta/"p12")
    relojes(args.carpeta, args.salida, args.casos)
