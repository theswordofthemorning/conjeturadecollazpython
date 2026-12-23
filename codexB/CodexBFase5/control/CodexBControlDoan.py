"""Codex B · Controles racionales y cartografía de las V.

Sólo aritmética entera. Reproduce el ejemplo de Doan (Zenodo 25525000,
prop. 4.5), construye un ciclo con marcas prescritas y transporta una ruta
de 45. El argumento sobre la bola completa está en CodexBMurosDoan.md.
Requiere el fichero de padres del laboratorio. No descarga ni escribe.
"""
from dataclasses import dataclass
from math import comb, gcd
from pathlib import Path
import runpy

RED = runpy.run_path(str(Path(__file__).with_name("CodexBDistancia.py")))
T, W, M, traza = (RED[k] for k in ("T", "W", "M", "traza"))


def constante(palabra):
    c = 0
    for i, letra in enumerate(palabra):
        if letra == "1":
            c = 3*c+(1 << i)
        else:
            assert letra == "0"
    return c


def modulo(x, w, q):
    return (3**w.count("1")*x+constante(w))*pow(2, -len(w), q) % q


def prefijo(x, a):
    p = ""
    for _ in range(a):
        p += str(x % 2)
        x = T(x)
    return p


def sufijo(x, b):
    """b pasos impares hacia atrás sin perder la condición de unidad."""
    camino = ""
    for _ in range(b):
        assert x % 3
        for t in range(4):
            if x % 9 in (2, 8):
                break
            x *= 2
        else:
            raise AssertionError
        x = (2*x-1)//3
        camino += "0"*t+"1"
    return camino[::-1]


@dataclass
class Ciclo:
    palabra: str
    c: int
    d: int
    posiciones: dict
    modulo: int


def fabricar(K, m, a, b, q, J, marcas):
    """Desde la marca i hasta la siguiente. Los largos K,m se eligen fuera."""
    M0 = 2**a*3**b*q
    D = 2**K-3**m
    assert D > 1 and gcd(D, M0) == 1 and gcd(q, 6) == 1
    assert J >= 1 and (pow(2, 2*J, q)-1) % q == (pow(3, J, q)-1) % q == 0
    A, B = "10"*J, "01"+"10"*(J-1)
    salto = (modulo(0, B, q)-modulo(0, A, q)) % q
    assert gcd(salto, q) == 1
    P = [prefijo(r, a) for r in marcas]
    Q = [sufijo(r, b) for r in marcas]
    fijo = "".join(P+Q)+A*((q-1)*len(marcas)+q)
    l0, l1 = K-m-fijo.count("0"), m-fijo.count("1")
    assert min(l0, l1) > 0
    segmentos, posiciones, k = [], {}, 0
    for i, r in enumerate(marcas):
        j = (i+1) % len(marcas)
        izq = P[i]+("0"*l0 if i == 0 else "")
        der = (A*q+"1"*l1 if i == 0 else "")+Q[j]
        s0 = modulo(r, izq+A*(q-1)+der, q)
        inc = salto*pow(3, der.count("1"), q)*pow(2, -len(der), q) % q
        n = (marcas[j]-s0)*pow(inc, -1, q) % q
        w = izq+B*n+A*(q-1-n)+der
        assert modulo(r, w, q) == marcas[j] % q
        if i == 0:
            inicio = len(izq)+len(A)*(q-1)
        posiciones[k] = r % M0
        k += len(w)
        segmentos.append(w)
    w = "".join(segmentos)
    w2 = w[:inicio]+B*q+w[inicio+len(A)*q:]
    dif = constante(B*q)-constante(A*q)
    assert 0 < dif < D
    c, c2 = constante(w), constante(w2)
    assert c2-c == 2**inicio*dif*3**w[inicio+len(A)*q:].count("1")
    if c % D == 0:
        w, c = w2, c2
    g = gcd(c, D)
    assert g < D and len(w) == K and w.count("1") == m
    return Ciclo(w, c//g, D//g, posiciones, M0)


def paso(c, d):
    return (3*c+d)//2 if c % 2 else c//2


def verificar(nombre, ciclo, X0=40):
    w, c, d = ciclo.palabra, ciclo.c, ciclo.d
    K, m = len(w), w.count("1")
    D = 2**K-3**m
    assert d > 1 and gcd(c, d) == 1 and gcd(d, 6*35) == 1
    assert D % d == 0 and constante(w)*d == D*c
    inv = pow(d, -1, ciclo.modulo)
    x = minimo = c
    for i, l in enumerate(w):
        assert x % 2 == int(l) and x > X0*d
        assert i == 0 or x != c
        if i in ciclo.posiciones:
            assert x*inv % ciclo.modulo == ciclo.posiciones[i]
        minimo = min(minimo, x)
        x = paso(x, d)
    assert x == c
    a = comb(K, m)
    assert a*10**90 < D
    e = 91
    while 10**e*a < D:
        e += 1
    assert 10**(e-1)*a < D <= 10**e*a
    partes = (minimo*10**9)//d
    dato = f"{partes//10**9},{partes%10**9:09d}" if partes.bit_length() < 250 else f"> 2^{(minimo//d).bit_length()-1}"
    print(f"{nombre}. K={K}, impares={m}, primer retorno={K}, "
          f"denominador reducido de {d.bit_length()} bits, mcd(d,210)=1.")
    print(f"  Mínimo truncado a 9 decimales {dato}. "
          f"binom(K,m)/D < 10^(-{e-1}). Marcas verificadas {len(ciclo.posiciones)}.")


def pareja(D, R):
    """Elige la subfamilia de CodexBDistanciaElegida.fabrica por CRT."""
    assert 2 <= D <= R
    m = 24+20*(D//2)+D % 2
    N = 45*(R+1)
    a, b = 2**(N-m), 3**N
    c = -3*pow(3, -m, a) % a
    c += a*((16*pow(2, -m, b)-c)*pow(a, -1, b) % b)
    x = 2**m*c-1
    assert x % M == 65535 and (x//2) % M == 327679
    assert (x-15) % (16*b) == 0
    s, p = traza(x, m+2)
    assert 4*s == 3**m*c-1 and (s+1) % 2**(N-m-2) == 0
    assert (s, p) == traza(x//2, m+1) and p == m
    return x, m, N


def llegan(x, tope=1000000):
    for i in range(tope):
        if x == 1:
            return i
        x = T(x)
    raise ValueError("Cota de control agotada")


def recorre(x, d, k):
    p = 0
    for _ in range(k):
        p += x % 2
        x = paso(x, d)
    return x, p

def cartografia():
    distancia, radio = 8, 8
    x, m, N = pareja(distancia, radio)
    z = x//2
    a, b = N+16, N+2
    o = fabricar(12060, 7609, a, b, 35, 12, [z])
    verificar("V marcada", o)
    c, d, Q = o.c, o.d, o.modulo
    umbral = 45*6**(2*N)
    Z = z+Q*(umbral//Q+1)
    X, C = 2*Z+1, 2*c+d
    assert Z > umbral and c > umbral*d and (c-Z*d) % Q == 0
    assert (X-x) % (6**N) == 0 and (C-X*d) % Q == 0
    assert X % M == 65535 and Z % M == 327679
    assert recorre(C, d, m+2) == recorre(c, d, m+1)
    assert recorre(c, d, m+1)[1] == m
    assert C % 3 == 0 and c % 3 != 0
    iX, iZ = llegan(X), llegan(Z)
    assert iX == iZ+1
    print(f"  D={distancia}, R={radio}, N={N}, X de {X.bit_length()} bits. "
          f"Congruencia módulo 2^{a}·3^{b}·35. Ambos centros Z y c/d > 45·6^{2*N}.")
    print(f"  En los enteros, X y Z llegan a 1 en {iX} y {iZ} pasos. "
          f"En la rejilla de denominador d, c/d es periódico y (2c+d)/d entra al mismo ciclo.")
    print(f"  Encuentro T en {m+2},{m+1} con pesos {m},{m}. "
          f"V clásica en {2*m+1},{2*m}.")
    r = RED["busca"](X, Z, 45, radio)
    assert r.estado == "mínima" and len(r.pasos) == distancia
    actual, di, dp = C, 0, 0
    inv = pow(d, -1, M)
    for k, e in enumerate(r.pasos, 1):
        i, j = e.i, e.j
        p, q = traza(e.x, i)[1], traza(e.y, j)[1]
        delta, resto = divmod((actual-d*e.x)*2**j*3**p, 2**i*3**q)
        assert resto == 0
        nuevo = e.y*d+delta
        assert nuevo > 40*d and nuevo*inv % M == e.y % M in W
        assert actual*inv % M == e.x % M in W
        s, w = recorre(actual, d, i)
        assert w == p and recorre(nuevo, d, j) == (s, q)
        di += i-j
        dp += p-q
        print(f"  {k}. {e.x%M} -> {e.y%M}, fechas {i},{j}, pesos {p},{q}, "
              f"vector acumulado ({di},{dp}).")
        actual = nuevo
    assert (actual, di, dp) == (c, 1, 0)
    print("  Se cotejó una ruta. La igualdad de las bolas se demuestra por transporte afín.")


def main():
    K, m = 6240, 3937
    D = 2**K-3**m
    c = 3**m-2**m
    assert gcd(c, D) == 1 and D % 5 == 3 and D % 7 == 5
    verificar("Doan, prop. 4.5", Ciclo("1"*m+"0"*(K-m), c, D, {}, 35))
    cartografia()
    marcas = [r for r in range(360) if r % 3 != 0]
    o = fabricar(31536, 19897, 3, 2, 5, 4, marcas)
    verificar("Todas las unidades en 3 módulo 360", o)
    assert len(o.posiciones) == len(set(o.posiciones.values())) == 240


if __name__ == "__main__":
    main()
