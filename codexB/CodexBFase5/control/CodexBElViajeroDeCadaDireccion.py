"""Control independiente de las rutas inversas y la proyección de R555–565."""
from pathlib import Path
from runpy import run_path

F = run_path(str(Path(__file__).with_name("CodexBFrenteTernario.py")))
T, traza, posicion, coste, escala = (F[n] for n in ("T", "traza", "posicion", "coste", "escala"))


def levantar(v):
    a, t = divmod(v, 3)
    return (2*a, 4*a+1, 16*a+9)[t]


def palabra(k, y):
    b = 2-y % 3
    v = ((y << b) + 1)//3
    assert 3*v-1 == y << b
    n, d = 0, 1+b
    pasos = []
    for j in range(k):
        t = v % 3
        n += 3**j*t
        d += 2**t
        u = levantar(v)
        assert traza(3*u-1, 2**t) == (3*v-1, 1)
        assert (3*v-1) << (2**t) == 3*(3*u-1)+2**int(t > 0)
        pasos.append(("1", "01", "0100")[t])
        v = u
    camino = "1" + "".join(reversed(pasos)) + "0"*b
    return n, b, d, 2*v-1, camino


def boton(x, b):
    return T(x+(2+b)*escala(x))


def coloca(y, a):
    q = escala(y)
    return q*a + y % q


def verifica(k):
    p = 3**(k+1)
    prefijos = (0, 1, 2, 3, 17, 2**87+3**61)
    imagen = set()
    min_d, max_d, unos = 10**6, 0, 0
    for y in range(2*p, 3*p):
        if y % 3 == 0:
            continue
        n, b, d, x, camino = palabra(k, y)
        assert posicion(k, n, b) == y and coste(k, n, b) == d
        assert (n, b) not in imagen
        imagen.add((n, b))
        assert 2 << d <= x < 3 << d and x % 2
        min_d, max_d = min(min_d, d), max(max_d, d)
        unos += b
        i = x % (1 << d)
        for a in prefijos:
            z = (a << d) + i
            assert traza(z, d) == (coloca(y, a), k+1)
            if a == 2:
                for c in camino:
                    assert int(c) == z % 2
                    z = T(z)
                assert z == y
            for bit in range(2):
                assert T(coloca(y, 2*a+bit)) == coloca(boton(y, bit), a)
        for j in range(3):
            u = y+(4+j)*p
            a, c, *_ = palabra(k+1, u)
            assert a % 3**k == n and c == b
            for bit in range(2):
                v = boton(u, bit)
                q = escala(v)//3
                assert 2*q+v % q == boton(y, (bit+j) % 2)
            for r in prefijos:
                assert coloca(u, r) == coloca(y, 3*r+j)
        if y == 65:
            print("65, índice, bit, precio, origen, sufijo, paridades", n, b, d, x, i, camino)
            print("Prefijos pequeños", [(a, (a << d)+i, coloca(y, a)) for a in prefijos[:5]])
    assert len(imagen) == 2*3**k and unos == 3**k
    assert min_d == k+1 and max_d == 4*k+2
    print(k+1, len(imagen), min_d, max_d, len(imagen)*len(prefijos), len(imagen)*3)


if __name__ == "__main__":
    print("Piso, puntos, d mínimo, d máximo, prefijos probados, levantamientos")
    for nivel in range(10):
        verifica(nivel)
