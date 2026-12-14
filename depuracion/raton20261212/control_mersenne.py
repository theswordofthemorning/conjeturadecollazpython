"""Control directo de la subida, el borde y los tiempos comunicados por Omar."""

import argparse
from fractions import Fraction
from retirar_fases import avanzar, candidato


def comprobar_borde(tope):
    total = 0
    for k in range(3, tope+1):
        for d in range(2, k, 2):
            a = pow(3, -d, 2**k)-1
            r = (3**d*(a+1)-1) >> k
            x = a
            peso = 0
            for _ in range(k):
                peso += x % 2
                x = avanzar(x, 1)
            if peso != d+1 or x != 3*r+1:
                continue
            # Comprobar el encuentro en el residuo de la familia levantado
            # a k+1 bits. El complemento de exponente B puede ser enorme.
            b = 2**(k-2)
            assert b > 3*k and b >= d+k+1
            for impar in (1, 3, 7):
                modulo = 2**(k+1)
                u = pow(3, b*impar-d, modulo)-1
                v = 3**d*(u+1)-1
                assert v % modulo == 2**k
                assert avanzar(u, k+1) == avanzar(v, k+1)
                if k <= 13:
                    x, y = 3**(b*impar)-1, 3**(b*impar-d)-1
                    assert avanzar(x, k+1) == avanzar(y, k+1)
                    assert {avanzar(x, i) for i in range(k+1)}.isdisjoint(
                        avanzar(y, i) for i in range(k+1))
            print("K d a r", k, d, a, r)
            total += 1
    print("Fichas con d par hasta K =", tope, total)


def comparar_barrera(tope):
    total = 0
    for b in range(2, tope+1):
        x = 3**b-1
        k = min((b-1)//3, (x & -x).bit_length()-1)
        prefijo = {avanzar(x, i) for i in range(k+1)}
        for c in range(1, b-1):
            y = 3**c-1
            for _ in range(k+1):
                assert y not in prefijo
                y = avanzar(y, 1)
            total += 1
        if b % 2 == 0:
            assert avanzar(x, 2) == avanzar(3**(b-1)-1, 2)
    print("Pares B,C con 1 <= C <= B-2, B hasta", tope, total)


def visita(x, limite):
    camino = {}
    for i in range(limite+1):
        if x in camino:
            raise ValueError("Repetición antes de llegar a 1")
        camino[x] = i
        if x == 1:
            return camino
        x = avanzar(x, 1)
    raise ValueError("Se agotó el límite de pasos de T")


def mejor(x, limite):
    camino = visita(x, limite)
    opciones = []
    for d in range(1, 8):
        y = candidato(x, d)
        for j in range(limite+1):
            if y in camino:
                opciones.append((camino[y], j, y, d))
                break
            y = avanzar(y, 1)
        else:
            raise ValueError("Se agotó el límite en un candidato")
    i, j, valor, d = min(opciones)
    return camino[1], i, j, valor, d


def medir(desde, hasta, paso, limite):
    filas = []
    for a in range(desde, hasta+1, paso):
        x = (27 << a)-88
        b = a-4
        assert avanzar(x, 8) == avanzar(2**b-1, 4) == (81 << (a-8))-1
        assert avanzar(x, a) == avanzar(2**b-1, b) == 3**b-1
        l, i, j, valor, d = mejor(x, limite)
        filas.append((Fraction(i, l), a, l, i, j, valor, d))
    print("A inicial, final, paso, casos, tope", desde, hasta, paso, len(filas), limite)
    print("Mínimo i, desempate j. Columnas i/L A L i j valor d.")
    for fila in filas:
        if fila[1] % 120 == 0 or fila[1] in (8, 9, 10):
            print(*fila)
    orden = sorted(filas)
    print("Extremos y mediana superior de i/L")
    for fila in (orden[0], orden[len(filas)//2], orden[-1]):
        print(*fila)
    print("i/L >= 99/100", sum(f[0] >= Fraction(99, 100) for f in filas))
    print("Valores de 11 a 35", sum(11 <= f[5] <= 35 for f in filas))
    print("Pasos restantes de 6 a 14", sum(6 <= f[2]-f[3] <= 14 for f in filas))
    print("Mayor valor en bits", max(f[5].bit_length() for f in filas))


def main():
    p = argparse.ArgumentParser()
    for campo in ("desde", "hasta", "paso", "limite", "barrera", "borde"):
        p.add_argument("--"+campo, type=int, required=True)
    args = p.parse_args()
    if not 8 <= args.desde <= args.hasta or min(args.paso, args.limite, args.barrera, args.borde) < 1:
        p.error("Se pide 8 ≤ desde ≤ hasta y parámetros positivos.")
    comprobar_borde(args.borde)
    comparar_barrera(args.barrera)
    medir(8, 10, 1, args.limite)
    medir(args.desde, args.hasta, args.paso, args.limite)


if __name__ == "__main__":
    main()
