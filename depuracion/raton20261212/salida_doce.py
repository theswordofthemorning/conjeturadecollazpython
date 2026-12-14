"""Ocho pasos tras la segunda imitación. Controles de SALIDA_DOCE.md."""

import argparse
from collections import Counter

from cotejar_tres_unos import caminar, paso


def firma(x, r):
    fin, s = caminar(x, r)
    return s, fin * 2**r - 3**s * (x + 1)


def saldos(q, r):
    s, c = firma(q - 1, r)
    # Para cada cuenta p se impone W+1 = 3^(s-p) Q en el anillo binario.
    return tuple(p - s for p in range(r + 1)
                 if firma(q * pow(3, s-p, 2**r) % 2**r - 1, r) == (p, c))


def por_pares(r):
    # Enumerar cada palabra por su resto de origen sin resolver la ecuación de p.
    tabla = {}
    for w in range(1, 2**r, 2):
        p, c = firma(w - 1, r)
        tabla.setdefault((w * 3**p % 2**r, c), []).append(p)
    for q in range(1, 2**r, 2):
        s, c = firma(q - 1, r)
        yield q, tuple(sorted(p-s for p in tabla[q * 3**s % 2**r, c]))


def tabla_saldos():
    for r in range(1, 9):
        balance = Counter()
        buenos = {}
        for q, ds in por_pares(r):
            assert ds == saldos(q, r)
            balance[ds] += 1
            if max(ds) >= 2:
                buenos[q] = ds
        assert buenos == ({} if r < 8 else {43: (-1, 0, 1, 2), 129: (0, 1, 2, 3)})
        print(f"r={r} cuentas={sorted(balance.items())} con d>=2: {buenos}")


def caso(a, qmod, indice):
    modulo = 2**(a+8)
    divisor = 3**(a+12)
    w = qmod * pow(3, -a, 256) % 256
    u = (2**a*w-1594319) * pow(9**6 * divisor, -1, modulo) % modulo * divisor
    if u < 2**21:
        u += modulo * divisor
    u += indice * modulo * divisor
    x = 786427 + 8**6 * u
    y = 1594318 + 9**6 * u
    q = (y+1) >> a
    assert u >= 2**21 and u % divisor == 0 and x % 96 == 91
    assert caminar(x, 18) == (y, 12) and y+1 == 2**a * q
    assert q * 3**a % 256 == qmod and caminar(y, a) == (3**a * q-1, a)
    assert 27 * (y+1) < 64 * x and 2 * (x+1) < y+1
    return x, y+1, 3**a * q


def llegadas(sitio, x, plazo):
    """Árbol físico completo hasta el presupuesto, podado por T(n)+1≤3(n+1)/2."""
    nivel = [sitio]
    lista = []
    cuenta = 0
    for j in range(plazo + 1):
        restantes = plazo - j
        maximo = (3**restantes * x - 1) // 2**restantes
        siguientes = []
        for n in nivel:
            cuenta += 1
            if n >= maximo:
                continue
            if n < x:
                lista.append((j, n))
            if j == plazo:
                continue
            siguientes.append(2*n)
            if n % 3 == 2:
                siguientes.append((2*n-1)//3)
        if not siguientes:
            break
        nivel = siguientes
    return sorted(lista), cuenta


def prediccion(a, y, qmod, r):
    if r < 8 or qmod not in (43, 129):
        return []
    pares = [(a+5, 3*y//8-1), (a+6, y//4-1)]
    if qmod == 129:
        pares.extend([(a+2, 27*y//64-1), (a+3, 9*y//32-1),
                      (a+4, 3*y//16-1), (a+5, y//8-1),
                      (a+5, 3*y//8-2), (a+6, y//4-2)])
    return sorted(pares)


def verificar(a, repeticiones):
    total = pruebas = pares = 0
    for qmod in range(1, 256, 2):
        for indice in range(repeticiones):
            x, y, q = caso(a, qmod, indice)
            n = q - 1
            for r in range(1, 9):
                n = paso(n)
                lista, cuenta = llegadas(n, x, a+6)
                esperado = prediccion(a, y, qmod, r)
                assert lista == esperado, (a, qmod, indice, r, lista, esperado)
                for j, m in esperado:
                    assert 0 < m < x and caminar(m, j)[0] == n
                total += cuenta
                pruebas += 1
                pares += len(lista)
    print(f"a={a}, sitios={pruebas}, nodos inversos={total}, parejas={pares}")
    assert pares == 10 * repeticiones


def ejecutar():
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--longitudes", type=int, nargs="+", required=True)
    argumentos.add_argument("--representantes", type=int, required=True)
    opciones = argumentos.parse_args()
    if not __debug__ or min(opciones.longitudes) < 110 or opciones.representantes < 1:
        raise ValueError("Usar a≥110, representantes positivos y aserciones habilitadas")
    assert 3**12 > 128 * 2**12
    assert 3 * 256 * 3**6 < 2**116
    assert 2 * 3**8 * 2**6 + 1 < 3**13
    assert 7 * 12 + 6 < 110-19
    tabla_saldos()
    for a in opciones.longitudes:
        verificar(a, opciones.representantes)


if __name__ == "__main__":
    ejecutar()
