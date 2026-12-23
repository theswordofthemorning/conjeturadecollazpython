"""Codex B · R224–238. Copias de paridad y dibujos que reaparecen
más arriba en un recorrido real. Control finito, sólo enteros.
"""
from collections import Counter
from math import gcd
from pathlib import Path
import runpy

R = runpy.run_path(str(Path(__file__).with_name("CodexBCincoLetras.py")))
T, W, U, lee, camino = (R[k] for k in ("T", "W", "U", "lee", "camino"))
palabra = R["S"]["palabra"]
assert __debug__


def dobles(N=16):
    print("Dos palabras contiguas de n pasos de T.")
    print("n, crecen, bajan, vuelven, mínimo que crece, crecen desde 1..2^n")
    for n in range(1, N+1):
        A = 2**n
        casos = Counter()
        menor = A*A+1
        pequeños = []
        for a in range(1, A+1):
            y, p, B, w = palabra(a, n)
            C = 3**p
            # x=a+A*t. La segunda palabra copia la primera si y+C*t ≡ a mod A.
            t = (a-y)*pow(C, -1, A) % A
            x = a+A*t
            z, q, b, ww = palabra(x, 2*n)
            u = y+C*t
            assert ww == w+w and q == 2*p and b == (A+C)*B
            assert A*u == C*x+B and A*z == C*u+B and (u-x) % A == 0
            G = gcd(abs(C-A), B)
            GG = gcd(abs(C*C-A*A), b)
            assert G == gcd(abs(C-A), abs(u-x)) and GG == (A+C)*G
            assert (C*C < A*A <= GG*GG) == (C < A)
            if 3**n*(x+1) <= A*A:
                assert x == u
            if C > A:
                assert u >= x+A and A*(x+A+1) <= C*(x+2**(n-p))
                casos["sube"] += 1
                menor = min(menor, x)
                if x <= A:
                    pequeños.append(x)
            else:
                assert u == x or u+A <= x
                casos["vuelve" if u == x else "baja"] += 1
        print(n, casos["sube"], casos["baja"], casos["vuelve"], menor, pequeños)
        assert sum(casos.values()) == A
    x = 2151
    assert x in W
    y, p, b, w = palabra(x, 12)
    z, q, c, v = palabra(y, 12)
    assert w == v and (y, z, p, q) == (10343, 49709, 9, 9) and b == c
    t = 0
    a = x
    while a != 1:
        a = T(a)
        t += 1
        assert t <= 70
    assert t == 70
    print("Raíz → padre", x, "→ t=0. Dos copias de", w, "alturas", x, y, z, "primer 1 en T", t)


def viaje(w):
    x = T(T(w))
    assert lee(x) == "D"
    sitios = [x]
    tiempos = [0]
    pesos = [0]
    while x != 2:
        x, n, p = U(x)
        sitios.append(x)
        tiempos.append(tiempos[-1]+n)
        pesos.append(pesos[-1]+p)
        assert len(sitios) <= 10000
    assert len(set(sitios)) == len(sitios)
    return sitios, tiempos, pesos, "".join(map(lee, sitios))


def ascensos(w):
    # En una llegada a 2 la palabra continúa por A para siempre.
    sitios, t, p, letras = viaje(w)
    ultimo = len(sitios)-1
    a = letras+"A"*(ultimo+2)
    for i, x in enumerate(sitios[:-1]):
        for j in range(i+1, ultimo):
            y = sitios[j]
            if x >= y or a[i] != a[j]:
                continue
            k = 1
            while a[i+k] == a[j+k]:
                k += 1
                assert i+k <= ultimo
            b = k-1
            L = t[i+b]-t[i]
            assert (y-x) % (9*2**L) == 0
            largo = t[j]-t[i]
            peso = p[j]-p[i]
            assert largo >= j-i and peso <= j-i
            if 2**largo >= 3**peso:
                assert x <= 16**(j-i)
                continue
            yield b, w, i, j, x, y, largo, peso, a[i:j+k]


def plazos():
    print("b, colores, plazo desde el mínimo si se evita el 1")
    for b in range(5):
        K = 5*4**b
        print(b, K, (K*(1636*K+1)+1)*K)
    # Cálculo directo contra las ocho filas y saltos de longitud acotada.
    for x in range(2, 589825, 9):
        for z in (x, x+6):
            a = z
            L = P = 0
            for d in range(1, 9):
                a, l, p = U(a)
                L += l
                P += p
                assert 0 <= 2**L*a-3**P*z <= 16**d
                if 2*16**d <= a < z:
                    assert a <= 2*3**d*(z-a)
    print("Control de los primeros ocho enlaces desde cada sitio hasta 589824")


def cuenta():
    print("Raíz → 6800 padres → t=0, sitios desde T². Antes de 2, con continuación en 2.")
    histograma = Counter()
    mejor = None
    maximo = Counter()
    for w in sorted(W):
        ancho = -1
        for caso in ascensos(w):
            b = caso[0]
            ancho = max(ancho, b)
            if mejor is None or b > mejor[0]:
                mejor = caso
            maximo[b] += 1
        histograma[ancho] += 1
    print("Mayor b del padre y cantidad. Menos uno indica ausencia", sorted(histograma.items()))
    print("b, padres con algún tramo, número de parejas de posiciones")
    for b in range(max(histograma)+1):
        print(b, sum(v for k, v in histograma.items() if k >= b),
              sum(v for k, v in maximo.items() if k >= b))
    b, w, i, j, x, y, L, P, a = mejor
    assert camino(x, j-i+b)[0] == a and a[:b+1] == a[j-i:]
    print("Primer ejemplo de mayor ancho, b, padre, i, j, x, y, L, P, palabra")
    print(*mejor)
    print("Comienzo y final", a[:b+1], a[j-i:])
    print("Los ejemplos terminan. Una aparición aislada no prueba recurrencia.")


if __name__ == "__main__":
    dobles()
    plazos()
    cuenta()

