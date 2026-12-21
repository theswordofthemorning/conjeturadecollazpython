"""Verificar las familias, la prolongación por abajo y los bordes de las bandas."""
from argparse import ArgumentParser
from collections import Counter
from csv import reader
from pathlib import Path


def avanzar(x):
    return (3*x+1)//2 if x % 2 else x//2


def recorrer(x, pasos, signo=False):
    w = 0
    pide = False
    for j in range(pasos+1):
        if signo and j >= 16:
            c = 4961*j//7863+1
            assert w >= c
            pide |= w == c
            if j < pasos and pide and x % 3 == 1:
                assert x % 2
                pide = False
        if j == pasos:
            return x, w
        w += x % 2
        x = avanzar(x)


def revisar_final(a, d, w, destino):
    ultimo = ((destino+1)*2**d-1)//3**w
    assert a <= ultimo
    pasos = 0
    hallados = []
    for z in range(a, ultimo+1):
        x, n = z, 0
        while x != 1:
            assert n < 20000
            if x >= destino:
                bajo, alto = destino, destino
                h = 0
                while alto < x:
                    bajo, alto = 2*bajo+alto+1, 3*alto+2
                    h += 1
                if bajo <= x and (h, x) != (1, 3*destino+2):
                    hallados.append((z, n, h))
            pasos += 1
            x = avanzar(x)
            n += 1
    assert hallados == [(a, d, 0)]
    return ultimo-a, pasos


def validar(fila, minimo):
    r, t, a, d, w, destino, z, l, p, u, inicio, socio = fila
    assert 0 < r < 589824 and 16 <= d <= 72 and 0 <= l <= 67
    assert minimo[:7] == [r, t, a, d, w, destino, 0]
    m, i, b = minimo[7:]
    assert 0 < m <= z < a and recorrer(m, i) == (3*destino+2, b)
    assert 2**d < 3**w < 2**(d+1) and p <= w+3
    ancho = 2**d*9
    paso = 2**l*3**(w+3-p)
    assert 0 < paso <= ancho and l-d <= 3
    assert a == 589824*t+r and inicio == 589824*u+r
    q, resto = divmod(t, 2**(d-16))
    assert u == resto and z-socio == q*paso and a-inicio == q*ancho
    for v in sorted({0, 1, q, q+1}):
        A, Z = inicio+ancho*v, socio+paso*v
        Y = destino+(v-q)*3**(w+2)
        assert 0 < Z < A < Y < 2*A
        assert recorrer(Z, l) == (3*Y+2, p)
        assert recorrer(A, d, True) == (Y, w)
    return revisar_final(a, d, w, destino)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--padres", type=Path, required=True)
    parser.add_argument("--tabla", type=Path, required=True)
    parser.add_argument("--minimos", type=Path, required=True)
    op = parser.parse_args()
    padres = [int(s.split()[0]) for s in op.padres.read_text().splitlines()]
    assert len(padres) == len(set(padres)) == 6800
    with op.tabla.open(encoding="utf-8") as tabla, op.minimos.open(encoding="utf-8") as minimos:
        filas = reader(tabla)
        assert next(filas) == "padre,t,a,d,w,Y,z,l,p,u,inicio,socio".split(",")
        frecuencias = Counter()
        for padre, fila, minimo in zip(sorted(padres), filas, reader(minimos), strict=True):
            f = list(map(int, fila))
            m = list(map(int, minimo))
            assert padre == f[0]
            exceso, pasos = validar(f, m)
            frecuencias[f[3]] += 1
            frecuencias["retraidas"] += int(f[1] != f[9])
            frecuencias["otro_socio"] += int(f[6] != m[7])
            frecuencias["exceso"] += exceso
            frecuencias["max_exceso"] = max(exceso, frecuencias["max_exceso"])
            frecuencias["pasos_adicionales"] += pasos
            frecuencias["l_max"] = max(f[7], frecuencias["l_max"])
            frecuencias["diferencia_max"] = max(f[7]-f[3], frecuencias["diferencia_max"])
            frecuencias["a_max"] = max(f[2], frecuencias["a_max"])
            frecuencias["baja_en_s_1"] += int(3**(f[4]+1) < 4*2**f[3])
    print("clave,cantidad")
    for clave in sorted(frecuencias, key=str):
        print(clave, frecuencias[clave], sep=",")


if __name__ == "__main__":
    main()
