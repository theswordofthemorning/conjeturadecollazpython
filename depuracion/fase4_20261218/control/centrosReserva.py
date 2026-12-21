"""Contraste de los dos barridos de centros y de los costes por longitud."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from csv import DictReader, reader
from fractions import Fraction
from pathlib import Path


def techo(x):
    return -(-x.numerator//x.denominator)


def recorrer(z, L):
    w = 0
    for _ in range(L):
        w += z & 1
        z = (3*z+1)//2 if z & 1 else z//2
    return z, w


def por_rachas(z, L):
    w = 0
    while L:
        a = z & 1
        y = z+a
        n = min(L, (y & -y).bit_length()-1)
        assert n
        z = (y >> n)*3**(a*n)-a
        w += a*n
        L -= n
    return z, w


def referencia(c, h):
    # Si tarda más de 4h, no llega con exactamente h divisiones pares.
    pares = 0
    for i in range(4*h+1):
        if c == 1:
            return i if pares == h else -1
        if c % 2 == 0:
            pares += 1
            c //= 2
        else:
            c = (3*c-1)//2
    return -1


def adelanto(L, B):
    t = 0
    while 2**(L+t) >= 65536*3**(B+t):
        t += 1
    return t


def pares(f):
    return (tuple(map(int, s.split())) for s in f)


def leer_control(archivo):
    with archivo.open(encoding="utf-8") as datos:
        filas = [list(map(int, r)) for r in reader(datos)]
    assert len({s[0] for s in filas}) == len(filas)
    return {L: (t, k) for L, t, k in filas}


def verificar(fuentes, rangos, tabla, cortes, reserva, umbral):
    recuento = Counter()
    altos = Counter()
    costosos = Counter()
    masa = Counter()
    con_centro = Counter()
    casos = []
    pos = {L: 0 for L in rangos}
    anterior = (-1, -1)
    for L, z in pares(fuentes[0]):
        assert anterior < (L, z) and z % 2
        anterior = L, z
        while z >= rangos[L][pos[L]][1]:
            pos[L] += 1
        assert rangos[L][pos[L]][0] <= z
        recuento[L] += 1
        y, w = recorrer(z, L)
        assert por_rachas(z, L) == (y, w)
        if y <= 2:
            continue
        assert next(fuentes[1]) == (L, z)
        altos[L] += 1
        if w < reserva+11:
            continue
        costosos[L] += 1
        for W in range(11, min(16, w-reserva)+1):
            h = w-reserva-W
            Y, resto = divmod(y, 3**h)
            if resto+2**h < 3**h:
                continue
            for r in tabla.get((Y, W), []):
                if L >= cortes[r]:
                    continue
                con_centro[L] += 1
                masa[r] += Fraction((65536*3**reserva)**2, 4**L)
                M = 3**h-resto
                assert 1 <= M <= 2**h
                k = referencia(M, h)
                t = adelanto(L, reserva)
                casos.append((r, L, z, h, y, M, k, t))
    assert next(fuentes[1], None) is None
    assert all(masa[r] <= umbral for r in cortes)
    return recuento, altos, costosos, con_centro, casos, masa


def main():
    parser = ArgumentParser(description=__doc__)
    for nombre in ["tabla", "cola", "ventanas", "lista1", "lista2",
                   "cuenta1", "cuenta2", "detalle", "cotas"]:
        parser.add_argument("--"+nombre, type=Path, required=True)
    parser.add_argument("--reserva", type=int, required=True)
    parser.add_argument("--cantidad", type=int, default=6800)
    parser.add_argument("--umbral", type=Fraction, required=True)
    op = parser.parse_args()
    tabla = defaultdict(list)
    with op.tabla.open(encoding="utf-8") as f:
        for fila in DictReader(f):
            r, _, a, y, w = map(int, fila.values())
            assert por_rachas(a, 16) == (y, w) and 11 <= w <= 16 and 3 <= a <= 3000000
            tabla[y, w].append(r)
    cortes, colas = {}, {}
    with op.cola.open(encoding="utf-8") as f:
        for fila in DictReader(f):
            r, L, u = map(int, fila.values())
            cortes[r] = L
            colas[r] = u
    assert len(cortes) == op.cantidad > 0 and set(cortes) == {r for v in tabla.values() for r in v}
    rangos = defaultdict(list)
    with op.ventanas.open(encoding="utf-8") as ventana:
        for L, u, v in pares(ventana):
            assert 0 < u < v and (not rangos[L] or rangos[L][-1][1] < u)
            rangos[L].append((u, v))
    A, B = leer_control(op.cuenta1), leer_control(op.cuenta2)
    assert set(rangos) == set(A) == set(B)
    with op.lista1.open(encoding="utf-8") as f, op.lista2.open(encoding="utf-8") as g:
        criba, altos, peso, hallados, casos, masa = verificar(
            (f, pares(g)), rangos, tabla, cortes, op.reserva, op.umbral)
    print("L,impares,delegados,altos,peso_suficiente,centros")
    for L, v in sorted(rangos.items()):
        t = sum(q//2-p//2 for p, q in v)
        assert A[L] == (t, criba[L]) and B[L] == (t, altos[L])
        print(L, t, criba[L], altos[L], peso[L], hallados[L], sep=",")
    with op.detalle.open("w", encoding="utf-8") as datos:
        print("padre,L,z,h,destino,M,primer_n,impares_extra", file=datos)
        for caso in sorted(casos):
            print(*caso, sep=",", file=datos)
    with op.cotas.open("w", encoding="utf-8") as datos:
        print("padre,corte,colax10a15,centrosx10a15,cotax10a15", file=datos)
        for r in sorted(cortes):
            u = colas[r]
            v = techo(masa[r]*10**15)
            print(r, cortes[r], u, v, u+v, sep=",", file=datos)
            assert Fraction(u+v, 10**15) < op.umbral


if __name__ == "__main__":
    main()
