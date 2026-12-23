"""R71–74. Segundo cálculo del umbral de los 6800 padres.

Usa colas por nivel y contadores de tres levantamientos, sin las franjas
de bits de la prueba Lean. Requiere sólo la biblioteca estándar.
"""
import argparse
from array import array
from collections import Counter
from math import gcd
from pathlib import Path
import runpy

R = runpy.run_path(str(Path(__file__).with_name("CodexBRelevos.py")))
G, M, W, T, traza, ficha, entradas, X, Y, Z = (R[k] for k in
    ("G", "M", "W", "T", "traza", "ficha", "entradas", "X", "Y", "Z"))
N, K = 3**16, 3**15
Z0, MOD = Z(0), Z(1)-Z(0)
PLAZO = 28
assert __debug__, "No usar -O, los controles forman parte del cálculo"


def recorre(plazo=PLAZO):
    """c[t] cuenta cuántos de t, t+K, t+2K entraron en niveles ya procesados."""
    d = bytearray([255])*N
    c = bytearray(K)
    frente = array("I")
    for g, p in G.values():
        if p > 12:
            continue
        for r in range(g, N, 3**(p+2)):
            assert r % 3 and d[r] == 255
            frente.append(r)
            d[r] = 0
    total = 0
    for j in range(plazo+1):
        total += len(frente)
        if j in (0, 8, 16, 20, 24, 26, 27, 28):
            print(f"hasta {16+j:2d}   nuevos {len(frente):8d}   vistos {total:8d}   sin cubrir {2*K-total:8d}")
        if j == plazo:
            break
        prox = array("I")
        for x in frente:
            y = (x+(x & 1)*N)//2
            if d[y] == 255:
                d[y] = j+1
                prox.append(y)
            t = x % K
            c[t] += 1
            if c[t] == 3:
                y = 3*t+1
                y = (y+(y & 1)*N)//2
                if d[y] == 255:
                    d[y] = j+1
                    prox.append(y)
        frente = prox
    assert total == 2*K-{27: 10517, 28: 1648}[plazo]
    return d


def refina(d):
    """Una respuesta negativa sólo provoca una partición más fina.
    La exclusión de la última clase exige una prueba inversa por separado.
    """
    visitas = 0
    finales = Counter()
    pendientes = Counter()
    residuo = []

    def prueba(x, modulo, pasos):
        nonlocal visitas
        visitas += 1
        if d[x % N] <= pasos:
            return True
        if pasos == 0 or modulo == N:
            return False
        if prueba(2*x % modulo, modulo, pasos-1):
            return True
        return x % 3 == 2 and prueba((2*x-1)//3 % (modulo//3), modulo//3, pasos-1)

    def separa(x, h, modulo):
        if prueba(x, modulo, PLAZO):
            finales[h] += 1
            return
        pendientes[h] += 1
        if h == 24:
            residuo.append((x, modulo))
            return
        for k in range(3):
            separa(x+k*modulo, h+1, 3*modulo)

    for x, s in enumerate(d):
        if s == 255 and x % 3:
            separa(x, 16, N)
    assert pendientes[16] == 1648 and residuo == [(Z0, MOD)]
    assert sum(finales.values())+len(residuo) == 1648+2*(sum(pendientes.values())-1)
    print("tritos   cubiertas al refinar   pendientes")
    for h in range(16, 25):
        print(f"{h:6d}   {finales[h]:20d}   {pendientes[h]:10d}")
    print("Visitas en la búsqueda de rutas", visitas)
    print("Una clase pendiente", Z0, "+", MOD, "n")


def entradas_afines():
    """Recorre en sentido inverso todas las entradas entre 16 y 44.
    Para cada y=A+B*n busca g_r mediante la condición de compatibilidad
    módulo mcd(B,3^(2+p_r)). Un resto compatible no se descarta aunque
    corresponda a una parte muy pequeña de la progresión.
    """
    indices = {}
    for r, (g, p) in G.items():
        for k in range(1, p+3):
            m = 3**k
            indices.setdefault((p, m, g % m), []).append(r)
    capa = [(Z0, MOD)]
    aciertos = []
    nodos = 0
    for i in range(29):
        prox = []
        for a, b in capa:
            assert b % 3 == 0
            if not a % 3:
                continue
            nodos += 1
            for p in R["PESOS"]:
                paso = 3**(p+2)
                m = gcd(paso, b)
                for r in indices.get((p, m, a % m), ()):
                    g = G[r][0]
                    assert m == paso and a >= g
                    aciertos.append((i+16, r, (a-g)//paso, b//paso))
            prox.append((2*a, 2*b))
            if a % 3 == 2:
                prox.append(((2*a-1)//3, 2*b//3))
        capa = prox
    assert aciertos == [(32, 92923, 4926944, 2**16*3**5),
                        (43, 524059, 3363460544, 2**27*3**4)]
    print("Nodos afines no múltiplos de tres", nodos)
    for j, r, t, s in aciertos:
        w = r+M*t
        x, p = traza(w, j)
        assert x == Z0 and M*s % 2**j == 0 and (M*s//2**j)*3**p == MOD
        print(f"fecha {j}   P_{r}({t}+{s} n)   peso a 16 = {G[r][1]}")
    for n in (0, 1, 2**100+3**58):
        x, y, z = X(n), Y(n), Z(n)
        assert 3*traza(x, 28)[0]+1 == 16*z == traza(y, 39)[0]
        assert traza(y, 38)[0] == 32*z
        assert traza(x, 29)[0] == 8*z == traza(y, 40)[0]
    print("V clásica en 16 Z(n), encuentro del atajo en 8 Z(n)")


def a_uno(x):
    c = [x]
    while c[-1] != 1:
        assert len(c) < 500
        c.append(T(c[-1]))
    return c


def testigos():
    pares = [
        (False, 44, 513801205, 1889806600921947, 5536542779631, 35),
        (True, 45, Z0, 293903667026367, 19417308703, 2),
    ]
    for ligeros, d, z, x, y, j in pares:
        assert x % M in W and y % M in W
        assert max(G[w % M][1] for w in (x, y)) <= 12
        posibles = list(entradas(z, 0, d, ligeros))
        assert (d, x) in posibles and all(k == d for k, _ in posibles)
        a, b = a_uno(x), a_uno(y)
        assert a[d] == z and a[d+1] == b[j] and z not in b and z not in (1, 2)
        print("Sólo pesos 11 y 12" if ligeros else "Todos los padres")
        print(f"primer acceso a {z} en {d}, con {len(posibles)} entradas a esa fecha")
        print(f"  {ficha(x)}   llega a 1 en {len(a)-1}")
        print(f"  {ficha(y)}   llega a 1 en {len(b)-1}")
        print(f"  encuentro en {a[d+1]} a fechas {d+1} y {j}")
    for t in (0, 1, 3**49+2**179):
        w = 1889806600921947+2**60*3**31*t
        assert w == R["P"](156507, 3204017810+2**44*3**29*t)
        assert traza(w, 44) == (513801205+3**43*M*t, 14)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--breve", action="store_true", help="omite el barrido de 16 tritos")
    args = p.parse_args()
    pesos = Counter(p for _, p in G.values())
    print("Padres por peso a 16", sorted(pesos.items()))
    assert pesos[11]+pesos[12] == 5090
    if not args.breve:
        refina(recorre())
    entradas_afines()
    testigos()


if __name__ == "__main__":
    main()
