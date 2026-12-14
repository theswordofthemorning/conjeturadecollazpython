"""Contraste por comparación de órbitas completas hasta cada horizonte."""

import argparse


def camino(b, pasos):
    x = 3**b-1
    valores = [x]
    for _ in range(pasos):
        x = (3*x+1)//2 if x % 2 else x//2
        valores.append(x)
    return valores


def sincronia(tope):
    # Compara todos los relojes de cada par, incluso si los exponentes coinciden.
    pares = reuniones = 0
    for b in range(1, tope+1):
        mayor = camino(b, b)
        for c in range(1, b+1):
            menor = camino(c, c)
            for i in range(c+1):
                for j in range(c+1):
                    pares += 1
                    if mayor[i] == menor[j]:
                        assert i == j
                        reuniones += 1
    assert camino(1, 0)[0] == camino(2, 2)[2]
    print("B máximo, comparaciones, igualdades, asíncronas", tope, pares, reuniones, 0)
    print("Fuera del límite Z_1 = T^2(Z_2) =", camino(1, 0)[0])


def clases(periodos):
    # Dos implementaciones. Para las pruebas de tiempo usamos los números
    # enteros completos. Para la tabla usamos solo los 14 bits de entrada.
    for n in range(2048*periodos):
        c = 32+2*n
        x, y = camino(c, 14), camino(c+4, 14)
        encuentros = [(i, j) for i, p in enumerate(x) for j, q in enumerate(y) if p == q]
        assert encuentros == ([(14, 14)] if n % 2048 in (627, 1006) else [])
        if encuentros:
            print("n B C relojes longitud en bits", n, c+4, c, encuentros, x[14].bit_length())
    fichas = []
    for a in range(0, 16384, 8):
        x, y = a, 81*a+80
        p = q = 0
        for _ in range(14):
            p += x % 2
            q += y % 2
            x = (x+(x & 1)*(2*x+1)) >> 1
            y = (y+(y & 1)*(2*y+1)) >> 1
        assert max(x, y) < 3**19
        if x == y and p == q+4:
            fichas.append((a, x, p, q))
    assert fichas == [(9944, 443, 6, 2), (10416, 155, 5, 1)]
    print("a, iterado, impares en a, impares en 81a+80", fichas)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--periodos", type=int, required=True)
    p.add_argument("--tope", type=int, required=True)
    args = p.parse_args()
    if min(args.periodos, args.tope) < 1:
        p.error("Ambos parámetros deben ser positivos.")
    sincronia(args.tope)
    clases(args.periodos)


if __name__ == "__main__":
    main()
