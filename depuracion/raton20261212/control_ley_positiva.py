"""Contraste de las dos familias positivas, las unidades y la partición del descenso."""

import argparse
from collections import Counter


def orbita(x, pasos):
    s = 0
    for _ in range(pasos):
        if x & 1:
            s += 1
            x = (3*x+1) >> 1
        else:
            x >>= 1
    return x, s


def trayectoria(x, pasos):
    return orbita(x, pasos)[0]


def comprobar_filas(parametros):
    for b, l, a, p, q in ((39449612, 103, 1, 49, 54), (220868066, 132, 2, 71, 70)):
        assert (4*b+1) % 243 == 81
        print("Inicio", b, "pasos", l)
        for d in range(8):
            z = (9**d*(4*b+1)-1)//4
            y, s = orbita(z, l)
            esperado = (a, p) if d == 0 else (1, q)
            assert (y, s+2*d+5) == esperado
            for t in parametros:
                x = b+2**l*243*t
                assert (4*x+1) % 243 == 81
                for _ in range(d):
                    x = 9*x+2
                assert trayectoria(x, l) == y+3**esperado[1]*t
            print("  d", d, "salida", y, "impares", s, "exponente", esperado[1])


def comprobar_unidades(parametros):
    vistos = set()
    for j in range(162):
        u = 47*pow(2, -j, 243) % 243
        assert u % 3 != 0 and 2**j*u % 243 == 47
        assert (4*2**(126+j)*u+1) % 243 == 81
        vistos.add(u)
    assert vistos == {t for t in range(243) if t % 3 != 0}
    print("Unidades cubiertas módulo 243", len(vistos))
    for d in range(1, 8):
        v = (9**d-1)//4
        a, s = orbita(v, 126)
        p = s+2*d
        assert a in (1, 2) and p >= 50
        for k in parametros:
            u = 47+243*k
            n = 2**126*u
            assert trayectoria(n, 126) == u
            for _ in range(d):
                n = 9*n+2
            assert trayectoria(n, 126) == 3**p*u+a
        print("  d", d, "salida", a, "exponente", p)


def clasificar(n):
    if n % 2 == 0:
        assert trayectoria(n, 1) == n//2
        return "par"
    if n % 3 == 2:
        m = (2*n-1)//3
        assert 0 < m < n and trayectoria(m, 1) == n
        return "inversa"
    if n % 4 == 1:
        assert 0 < trayectoria(n, 2) < n
        return "dos pasos"
    if n % 3 == 0:
        r, t = 0, n
        while t % 3 == 0:
            t //= 3
            r += 1
        assert n == 3**r*t and n % 4 == 3 and 0 < t < n
        assert trayectoria(n, 1) == trayectoria(3**(r+1)*t+1, 1)
        return "alto" if r >= 48 else "r entre 1 y 47"
    assert n % 12 == 7
    m = (2*n+1)//3
    assert 0 < m < n and trayectoria(n, 2) == trayectoria(9*m, 3)
    if n % 36 == 31:
        u = (8*n-5)//9
        assert 0 < u < n and trayectoria(u, 3) == n
        return "31 módulo 36"
    assert m % 8 == 5 and m % 3 != 0
    return "r=2 adicional"


def main():
    lector = argparse.ArgumentParser(description=__doc__)
    lector.add_argument("--parametros", nargs="+", required=True, type=int)
    lector.add_argument("--limite", required=True, type=int)
    opciones = lector.parse_args()
    if min(opciones.parametros) < 0 or opciones.limite < 2:
        lector.error("Índices naturales y límite mínimo 2")
    comprobar_filas(opciones.parametros)
    comprobar_unidades(opciones.parametros)
    cuenta = Counter(clasificar(i) for i in range(2, opciones.limite+1))
    print("Partición entre 2 y", opciones.limite, sorted(cuenta.items()))
    for r in (1, 2, 47, 48, 49, 126):
        t = 1 if r % 2 else 7
        tipo = clasificar(3**r*t)
        assert tipo == ("alto" if r >= 48 else "r entre 1 y 47")
        print("Borde r", r, "t", t, tipo)
    print("Se comprueban las identidades de transporte y las clases. Las reuniones siguen abiertas.")


if __name__ == "__main__":
    main()
