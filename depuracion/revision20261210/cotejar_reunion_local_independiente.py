"""Chequeo independiente del teorema de reunión local con dos relojes.

Escrito desde cero (no reutiliza los cotejos de Codex).
1. U tarda 1..4 pasos y tiene a lo sumo una salida impar (la última).
2. Las dos raíces inversas de la tabla reproducen U hacia delante.
3. d_h y e_h exactos por restos módulo 3^(h+2); comparación con theta^h.
4. Partición: el promedio sobre r de sum(lambda) es 1; E[sqrt(lambda)] <= mu2^h.
5. Conteo físico de mínimos locales etiquetados en intervalos a varias alturas.
6. Comparación con la cota tipo Cigarras (reloj físico fijo k=floor(log2 X)).
"""
import math, sys
from fractions import Fraction

def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

def enB(n):
    return n % 9 in (2, 8)

def U(n):
    x, l, s = n, 0, 0
    while True:
        if x % 2:
            x = (3 * x + 1) // 2; s += 1
            impar_ultimo = True
        else:
            x //= 2
            impar_ultimo = False
        l += 1
        if enB(x):
            return x, l, s
        assert not impar_ultimo, "una salida impar debe entrar en B"
        assert l < 4, "U no puede tardar mas de 4"

def etiqueta(p, h):
    x, l, s = p, 0, 0
    for _ in range(h):
        x, a, b = U(x); l += a; s += b
    return x, l, s

E_TABLA = {2: 1, 8: 2, 11: 3, 17: 0, 20: 1, 26: 0}

def padres(y):
    """Las dos raíces inversas: (origen, pasos físicos, impares)."""
    a = (4 * y, 2, 0) if y % 9 == 2 else (16 * y, 4, 0)
    e = E_TABLA[y % 27]
    v = ((2 * y - 1) // 3 * 2 ** e, e + 1, 1)
    return a, v

# 1 y 2
for y in range(2, 20000):
    if not enB(y):
        continue
    for (o, l, s) in padres(y):
        assert enB(o) and U(o) == (y, l, s), (y, o)
for n in range(1, 200000):
    if enB(n):
        U(n)
print("1-2 OK: U en 1..4 pasos, raices inversas coherentes hasta 20000")

mu2 = math.sqrt(3 / 8) + (math.sqrt(3) + 1) / 8
theta = mu2 ** (2 / 3)
gamma = math.log(3) / math.log(3 / theta)
print(f"mu2={mu2:.10f} theta={theta:.10f} gamma={gamma:.10f}")

# 3 y 4: exactos
def ramas(y, h):
    out = []
    def dfs(z, k, l, s):
        if k == h:
            out.append((s, l)); return
        for (o, a, b) in padres(z):
            dfs(o, k + 1, l + a, s + b)
    dfs(y, 0, 0, 0)
    return out

esperados = {1: Fraction(41, 48), 2: Fraction(143, 192), 3: Fraction(1519, 2304),
             4: Fraction(1357, 2304), 5: Fraction(19565, 36864)}
HMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 7
eh = {}
for h in range(1, HMAX + 1):
    M = 3 ** (h + 2)
    restos = [r for r in range(M) if r % 9 in (2, 8)]
    sumaL = Fraction(0); sumaE = Fraction(0); sumaLam = Fraction(0); m32 = 0.0
    for r in restos:
        rs = ramas(r, h)
        lam = [Fraction(3 ** s, 2 ** l) for (s, l) in rs]
        sumaL += max(lam)
        sumaE += sum(Fraction(3 ** s, 2 ** l) for (s, l) in set(rs))
        sumaLam += sum(lam)
        m32 += sum(float(x) ** 1.5 for x in lam)
    n = len(restos)
    d = sumaL / n; e = sumaE / n
    eh[h] = e
    K = (h + 1) * (4 * h + 1)
    ok = "" if h not in esperados else (" coincide" if d == esperados[h] else " DISTINTO")
    print(f"h={h}: d_h={float(d):.6f}{ok} <= theta^h={theta**h:.6f}: {float(d) <= theta**h}; "
          f"e_h={float(e):.6f} <= K^(1/3)theta^h={K**(1/3)*theta**h:.4f}: {float(e) <= K**(1/3)*theta**h}; "
          f"prom sum lambda={sumaLam/n}; E[sqrt lam]={m32/n:.6f} <= mu2^h={mu2**h:.6f}")
    if h == 5:
        print("   e_5 =", e, "(Codex: 60859/65536)", e == Fraction(60859, 65536))

# 5: conteo físico en intervalos
def minimos_locales(b, X, h):
    vistos = set()
    for p in range(b + 1, b + X + 1):
        if enB(p):
            vistos.add(etiqueta(p, h))
    return len(vistos)

def etiquetas_fisicas(b, X, k):
    vistos = set()
    for p in range(b + 1, b + X + 1):
        if enB(p):
            x, s = p, 0
            for _ in range(k):
                if x % 2:
                    s += 1
                x = T(x)
            vistos.add((x, s))
    return len(vistos)

X = 50000
alturas = [0, 10 ** 6, 10 ** 12, 10 ** 18, 2 ** 100 + 12345, 3 ** 80 + 7]
for h in (5, 6):
    if h not in eh:
        continue
    pred = Fraction(2, 9) * X * eh[h]
    res = [minimos_locales(b, X, h) for b in alturas]
    print(f"intervalo X={X}, h={h}: prediccion (2/9)X e_h={float(pred):.1f}; conteos por altura {res}")
k = int(math.log2(X))
res = [etiquetas_fisicas(b, X, k) for b in alturas]
print(f"tipo Cigarras, reloj fisico k={k}: sitios de B sin menor de igual (T^k,S_k): {res} de ~{2*X//9}")

# 7: el tercer reloj sale de la etiqueta física con un contador de visitas a B.
# Si (C^k, J_k, V_k) coinciden, los caminos se juntaron en t0<=k en un sitio de B
# con las mismas visitas e impares previos; luego comparten la etiqueta de U a profundidad k.
def triple(p, k):
    x, s, v = p, 0, 0
    for _ in range(k):
        if x % 2:
            s += 1
        x = T(x)
        if enB(x):
            v += 1
    return x, s, v

k = int(math.log2(X))
for b in alturas:
    grupos = {}
    for p in range(b + 1, b + X + 1):
        if enB(p):
            grupos.setdefault(triple(p, k), []).append(p)
    fallos = sum(1 for g in grupos.values() if len({etiqueta(q, k) for q in g}) > 1)
    dobles = sum(1 for (y, s), n in __import__('collections').Counter((y, s) for (y, s, v) in grupos).items() if n > 1)
    print(f"altura {b}: etiquetas triples {len(grupos)}; grupos con distinta etiqueta de U a profundidad {k}: {fallos}; "
          f"etiquetas fisicas partidas por el contador de visitas: {dobles}")
A = lambda kk: sum(min(math.comb(kk, s), 3 ** s) for s in range(kk + 1))
print(f"cota elemental: 3(k+1)A(k) = {3*(k+1)*A(k)} con A({k}) <= {A(k)}; exponente 0,96538 frente a 0,97214")
