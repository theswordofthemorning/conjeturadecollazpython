"""Codex B · R380–396. Controles por palabras y aritmética entera.
El levantamiento elige los bits de la semilla. Otro recorrido de T verifica
el texto y las alturas. La búsqueda de la primera pareja desconoce la fase.
"""
from hashlib import sha256
from pathlib import Path
import runpy

F = runpy.run_path(str(Path(__file__).with_name("CodexBFechaDeUnaPareja.py")))
M, W, T, v, camino, primera = (F[k] for k in ("M", "W", "T", "v", "camino", "primera"))
assert __debug__ and len(W) == 6800 and M == 589824


def texto(x, largo):
    return bytes(y & 1 for y in camino(x, largo)[:-1])


def escribe(a, b, h, s):
    d = 16+b
    x = a
    q = 3**(2+h)
    assert texto(x, d) == s[:d] and 0 < a < q << d
    y = camino(a, d)[-1]
    paso = q*3**sum(s[:d])
    for i in range(d, len(s)):
        if y % 2 != s[i]:
            x += q << i
            y += paso
        assert y % 2 == s[i]
        if s[i]:
            paso *= 3
        y = T(y)
    ruta = camino(x, len(s))
    assert ruta[-1] == y and bytes(m & 1 for m in ruta[:-1]) == s
    assert x % (q << d) == a and x < (q << len(s))
    assert texto(x+(q << len(s)), len(s)) == s
    assert texto(x+(q << (len(s)-1)), len(s)) != s
    return ruta


def primeras(s):
    # Cada número de clase representa la palabra entera de longitud 2^j.
    # Las parejas de clases permiten solapar dos de ellas. Sin colisiones.
    tablas = [list(s)]
    k = 1
    while 2*k <= len(s):
        ids = {}
        anterior = tablas[-1]
        tablas.append([ids.setdefault(t, len(ids))
                       for t in zip(anterior, anterior[k:])])
        k *= 2
    resultado = [None]
    for k in range(1, len(s)//2+1):
        j = k.bit_length()-1
        cola = k-(1 << j)
        tab = tablas[j]
        vistos = {}
        for i in range(k+1):
            clave = tab[i], tab[i+cola]
            if clave in vistos:
                resultado.append((vistos[clave], i))
                break
            vistos[clave] = i
        else:
            resultado.append(None)
    return resultado


def tira(n):
    return bytes(int(i % 4 == (0 if i < n+2 else 3 if i < 2*n+8 else 2))
                 for i in range(2*(2*n+9)))


def comprueba(a, b, h, n=37):
    assert a % M in W and n >= 35 and n % 4 == 1
    d = 16+b
    L = 3*d+6
    w = tira(n)
    H = L*(2*n+9)
    p = primeras(w)
    objetivos = [(2, n), (0, n+2), (n, n+4), (0, n+6)]
    assert [p[j] for j in range(n, n+7) if p[j] and p[j][1] == j] == objetivos
    for u in (1, 0):
        bloque = texto(a, d)+bytes([u])+bytes([1-u])*(L-d-2)
        s = b"".join(bloque+bytes([letra]) for letra in w)
        assert len(s) == 2*H
        y = escribe(a, b, h, s)
        pares = primeras(s)
        for k in range(L, H+1):
            esperada = None if p[k//L] is None else tuple(i*L for i in p[k//L])
            assert pares[k] == esperada
            if esperada:
                i, j = esperada
                assert y[i] != y[j] and v(y[j]-y[i]) >= k
        for j in range(L, 2*H+1, L):
            if u:
                assert 64*y[j] <= y[j-L]
            else:
                assert 8*y[j-L] <= y[j]
        cuentas = 0
        for j in range(1, H//L+1):
            for i in range(j):
                m = 0
                while j+m < len(w) and w[j+m] == w[i+m]:
                    m += 1
                for fase in range(L):
                    delta = y[j*L+fase]-y[i*L+fase]
                    if j+m < len(w):
                        assert delta and v(delta) == (m+1)*L-1-fase
                        cuentas += 1
                    else:
                        assert delta % (1 << (m*L-fase)) == 0
        for i, j in objetivos:
            assert primera(y, j*L) == (i*L, j*L)
        assert [(i, j) for k in range(n*L, (n+7)*L)
                if pares[k] for i, j in [pares[k]] if j == k] == [
                    (i*L, j*L) for i, j in objetivos]
        x = y[0]
        firma = sha256(x.to_bytes((x.bit_length()+7)//8, "big")).hexdigest()
        print(f"r={a%M} b={b} h={h} c={(a-a%M)//M} n={n} L={L} H={H} u={u}")
        print(f"anchos={H-L+1} relojes_con_ruptura={cuentas} bits_iniciales={x.bit_length()} bits_finales={y[-1].bit_length()}")
        print("parejas", *[(i*L, j*L) for i, j in objetivos])
        print("sha256_semilla_entero_sin_signo_big_endian", firma)


if __name__ == "__main__":
    comprueba(327679, 0, 0)
    comprueba(327679+M*5, 2, 1)
    print("OK")
