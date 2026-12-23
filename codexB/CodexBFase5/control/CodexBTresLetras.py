"""Codex B · R239–245. Árbol finito de palabras de sitios.

La prueba general en Lean usa una lista de claves. Este contraste
guarda únicamente el saldo más reciente de cada cadena literal y
evalúa todas las coincidencias por fracciones exactas en las dos rutas.
"""
from collections import Counter
from pathlib import Path
import runpy

A = runpy.run_path(str(Path(__file__).with_name("CodexBCincoLetras.py")))
T, W, M, U, lee, sitio, camino, crece, tipo, LETRAS, FILAS = (
    A[k] for k in ("T", "W", "M", "U", "lee", "sitio", "camino", "crece",
                   "tipo", "LETRAS", "FILAS"))
assert __debug__
COSTES = {(a, t): 2593*p-1636*l for a, t, _, l, p, _ in FILAS}
MAXIMO = {a: max(d for (u, _), d in COSTES.items() if u == a) for a in LETRAS}


def enumera(b, otra=False):
    """La letra final exige al menos una continuación de saldo no negativo."""
    estados = {}
    largos = Counter()
    descartes = Counter()
    tarde = []

    def visita(w, s):
        n = len(w)-1
        if s[-1]+MAXIMO[w[-1]] < 0:
            descartes["sin paso"] += 1
            return
        if otra and w.endswith("DDE") and s[-3] <= 1636:
            descartes["otra rama"] += 1
            return
        i = n-b
        a = w[i:] if i >= 0 else None
        z = estados.get(a)
        if i >= 0:
            if z is not None and z < s[i]:
                descartes["regreso mayor"] += 1
                return
            estados[a] = s[i]
        largos[n] += 1
        if tarde and n > len(tarde[0])-1:
            tarde.clear()
        if not tarde or len(w) == len(tarde[0]):
            tarde.append(w)
        for u in LETRAS:
            d = COSTES.get((w[-1], tipo(u)))
            if d is not None and s[-1]+d >= 0:
                visita(w+u, s+[s[-1]+d])
        if i >= 0:
            if z is None:
                del estados[a]
            else:
                estados[a] = z

    for a in LETRAS:
        visita(a, [0])
    print("b", b, "V adicional", otra, "prefijos aceptados", sum(largos.values()))
    print("Último j sin regreso mayor", max(largos)-b, "descartes", sorted(descartes.items()))
    print("Prefijos más largos", *tarde)
    return max(largos)-b+1, tarde


def realiza(w):
    a = w[-1]
    di = {a: (next(k for k in range(1, 73) if sitio(k) and lee(k) == a), 72)}
    for i in range(len(w)-2, -1, -1):
        di = {s: par for s, par in crece(di) if s[0] == w[i]}
    g, m = di[w]
    assert g % 9 == 8
    for j in range(9):
        z = g+j*m
        v = (4*z-5)//9
        if v % M in W:
            assert T(T(v)) == z
            return v
    raise AssertionError("No se encontró una cabecera de padre")


def primera(x, b, longitud):
    w, _, _, zs = camino(x, longitud)
    for j in range(1, longitud-b+1):
        for i in range(j):
            if w[i:i+b+1] == w[j:j+b+1] and zs[i] < zs[j]:
                _, l, p, _ = camino(zs[i], j-i)
                assert 3**p > 2**l
                return i, j, l, p
    raise AssertionError("Falta el regreso")


def testigo(w, n):
    a = w+"D"
    v = realiza(a)
    x = T(T(v))
    b = 2
    palabra, L, P, zs = camino(x, n+b)
    assert palabra == a and min(zs) == x
    assert all(3**camino(x, i)[2] >= 2**camino(x, i)[1] for i in range(n+b+1))
    i, j, l, p = primera(x, b, n+b)
    assert j == n
    bits = max(0, L+3-14)
    t = v//M
    u = t % 2**bits
    print("Padre", v % M, "índice", t, "viajero", v, "T²", x)
    print("Subfamilia, bits", bits, "tritos 0, resto del índice", u)
    print("Palabra", a, "tiempo total", L, "peso", P)
    print("Primera pareja i j L P salida llegada", i, j, l, p, zs[i], zs[j])
    for q in (0, 1, 2, 101):
        y = T(T(v % M+M*(u+2**bits*q)))
        assert camino(y, n+b)[0] == a
        assert primera(y, b, n+b) == (i, j, l, p)
    menores = 0
    for k in range(len(w)-2):
        if w[k:k+3] == "DDE":
            y = zs[k]
            z = y//2
            assert sitio(z) and y % 16 == 3 and T(T(T(z))) == T(T(T(T(y))))
            if z < x:
                menores += 1
                print("Otra entrada menor, posición, D, compañero, encuentro", k, y, z, T(T(T(z))))
    assert (menores == 0) == (n == 34)
    repeticiones = (n-4)//6
    assert w == "DDD"+"ADDEAD"*repeticiones+"ADD"
    for k in range(3, 3+6*repeticiones, 6):
        assert 256*zs[k+6] == 243*zs[k]+395
    print("Tramos consecutivos ADDEAD de tiempo ocho y peso cinco", repeticiones)
    z = v
    for k in range(10001):
        if z == 1:
            print("Primer 1 desde el viajero en T", k)
            break
        z = T(z)
    else:
        raise ArithmeticError("Tope agotado")


def main():
    assert enumera(0)[0] == 2 and enumera(1)[0] == 4
    for otra, limite in ((False, 46), (True, 34)):
        n, (w,) = enumera(2, otra)
        assert n == limite
        testigo(w, n)


if __name__ == "__main__":
    main()

