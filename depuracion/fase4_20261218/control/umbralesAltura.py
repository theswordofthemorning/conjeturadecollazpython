"""Ganancia por enumeración de palabras y verificación de las separaciones."""
from argparse import ArgumentParser
from pathlib import Path


def t(x):
    return (3*x+1)//2 if x % 2 else x//2


def comprobar_bajos():
    for x in range(2, 65536):
        y = t(x)
        while y > x:
            y = t(y)
        assert y < x


def ganancias(k):
    mayor = 3**k
    opciones = set()
    tabla = [(1, 1, 0, 0)]*mayor

    def palabra(l, p, b):
        if (2 << l) >= mayor or p == k:
            return
        palabra(l+1, p, 2*b)
        u, v = 3**(p+1), 2**(l+1)
        a = 2*b+3**p
        if u > v:
            r = a*pow(v, -1, u) % u
            if (r, p+1, l+1) not in opciones:
                opciones.add((r, p+1, l+1))
                for x in range(r, mayor, u):
                    f, g, _, _ = tabla[x]
                    if u*g > v*f:
                        tabla[x] = u, v, p+1, l+1
        palabra(l+1, p+1, a)

    palabra(0, 0, 0)
    return [r[2:] for r in tabla]


def aristas(ruta):
    filas = [list(map(int, s.split("⟨")[1].split("⟩")[0].split(",")))
             for s in ruta.read_text(encoding="utf-8").splitlines()
             if s.startswith("  ⟨")]
    assert len(filas) == 92 and filas[:3] == [[1, 1, 0, 0, 0], [1, 1, 0, 1, 1], [1, 3, -2, 3, 2]]
    for p, q, d, par, impar in filas:
        assert p > 0 and q > 0 and p % 2 and q % 2
        for i, h in enumerate((par, impar)):
            if h:
                u, v, c, _, _ = filas[h]
                b = (i+d) % 2
                assert v*3**b*p == q*u*3**i
                assert v*(3**b*d+q*b) == q*(u*i+2*c)
    return filas


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--tritos", required=True, type=int)
    parser.add_argument("--vecino", required=True, type=Path)
    parser.add_argument("--salida", required=True, type=Path)
    op = parser.parse_args()
    k = op.tritos
    assert 1 <= k <= 10
    comprobar_bajos()
    x = 65536
    assert 500*(3*x+1)**389+1000*(3*x)**388 < 501*(3*x)**389
    # Entre 1 y 501/500 no hay cociente de las potencias pertinentes.
    pisos = [0]
    for d in range(1, 391):
        p = d*4961//7863
        assert 501*3**p < 500*2**d and 501*2**d < 500*3**(p+1)
        pisos.append(p)
    tabla = aristas(op.vecino)
    with op.salida.open("w", encoding="utf-8") as f:
        print(len(tabla), file=f)
        for fila in tabla:
            print(*fila, file=f)
    print(k)
    print(*pisos)
    M = 3**k
    baja, alta = ganancias(k), ganancias(k+1)
    for z in range(M):
        print(*baja[z], *alta[3*z+1], *alta[3*z+2], sep=" ")


if __name__ == "__main__":
    main()
