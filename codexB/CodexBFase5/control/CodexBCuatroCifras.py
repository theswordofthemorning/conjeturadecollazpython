"""Codex B · R248–262. Contraste directo en las ocho filas.

La rama de la izquierda se prolonga algebraicamente. El contraste
lee el nuevo sitio con T y compara letras, relojes, signos y códigos.
La enumeración de longitudes 1 a 8 es finita. El mínimo general
de marcas con ventana fija tiene una demostración separada.
"""
from collections import Counter
from pathlib import Path
import runpy

AUX = runpy.run_path(str(Path(__file__).with_name("CodexBCincoLetras.py")))
T, U, tipo, orden, lee, FILAS, camino, W, M = (
    AUX[k] for k in ("T", "U", "tipo", "orden", "lee", "FILAS", "camino", "W", "M"))
assert __debug__

# La última coordenada se conserva como un tipo. Cada entrada
# especifica una fila de la tabla según la cifra y ese tipo.
ATRAS = {(orden(a), t): (a, g, l, p, h) for a, t, g, l, p, h in FILAS}
assert len(ATRAS) == 8


def extiende(x, m, digito):
    a, g, l, p, h = ATRAS[digito, x % 9]
    # U(g+9·2^l j) = h+9·3^p j. Impone U ≡ x módulo 9·m.
    j = ((x-h)//9 * pow(3**p, -1, m)) % m
    w = g + (9*j << l)
    y, L, P = U(w)
    assert (L, P, lee(w), y % (9*m)) == (l, p, a, x)
    return w, m << l


def marca(s):
    z = sum((3-orden(a)) << (2*i) for i, a in enumerate(s))
    if z == 0 and tipo(s[0]) == 8:
        return 4**len(s)
    return z


def decodifica(c, b, destino):
    k = 0 if c == 4**b else c
    filas = []
    for i in reversed(range(b)):
        digito = 3-((k >> (2*i)) & 3)
        a, _, l, p, _ = ATRAS[digito, destino]
        filas.append((a, l, p))
        destino = tipo(a)
    filas.reverse()
    assert marca("".join(a for a, _, _ in filas)) == c
    return filas


def incluye(x, n, l, p, B, w):
    # Imponemos un índice en una progresión con paso impar.
    A, C, d = 2**l, 3**p, len(w)
    k = 9*73*3**2
    m = A**(n+1)
    j = ((B-(A-C)*x)*pow((A-C)*k, -1, m)) % m
    y = x+k*(j+A**n)
    D = abs((A-C)*y-B)
    assert D % A**n == 0 and D % m != 0
    valor = y
    for i in range(n+1):
        s, t, u, ruta = camino(valor, d)
        coincide = s[:-1] == w and ruta[-1] % 9 == x % 9
        assert coincide == (i < n)
        if coincide:
            assert (t, u, A*ruta[-1]) == (l, p, C*valor+B)
        valor = ruta[-1]
    return y


def general(maximo=8):
    print("b   filas    marcas   cerrados   expansivos   puntos enteros positivos")
    mapa = {(0,t): (t,1) for t in (2,8)}
    for b in range(1, maximo+1):
        mapa = {(4*c+d,t): extiende(x,m,d) for (c,t),(x,m) in mapa.items() for d in range(4)}
        assert len(mapa) == 2*4**b
        marcas = {}
        cierres = Counter()
        signos = Counter()
        suben = 0
        fijos = []
        for (c,t),(x,m) in mapa.items():
            s,L,P,ruta = camino(x,b)
            w = s[:-1]
            assert t == ruta[-1] % 9 and m == 2**L and x < 9*m
            assert sum(orden(a) << (2*i) for i,a in enumerate(w)) == c
            signos[t] += 2 if x % 9 == 2 else -3
            k = marca(w)
            assert marcas.setdefault(k,(x % 9,c)) == (x % 9,c)
            assert decodifica(k,b,t) == [(lee(v),*U(v)[1:]) for v in ruta[:-1]]
            if x % 9 != t:
                continue
            cierres[c] += 1
            C = 3**P
            B = m*ruta[-1]-C*x
            assert B >= 0
            suben += C > m
            if m > C and B and B % (m-C) == 0:
                z = B//(m-C)
                assert (z-x) % (9*m) == 0 and camino(z,b)[-1][-1] == z
                fijos.append(z)
            incluye(x,3,L,P,B,w)
        assert signos[2] == 2*(-1)**b and signos[8] == -3*(-1)**b
        assert sorted(marcas) == list(range(4**b+1))
        assert all(cierres[i] == 1 for i in range(4**b-1))
        assert cierres[4**b-1] == 1+(-1)**b
        assert fijos == [2]
        print(b,len(mapa),len(marcas),sum(cierres.values()),suben,*fijos)
    print("Tres copias exactas y ruptura de la cuarta en cada bloque cerrado, paso 9·73·3²")


def recorrido():
    tipos = {b:{} for b in (1,2,3,4,5)}
    print("Raíz → 6800 padres → representantes de índice cero. Comienzo en T²")
    for r in sorted(W):
        x = T(T(r))
        for b, di in tipos.items():
            s,_,_,ruta = camino(x,2*b)
            h,k = marca(s[:b]),marca(s[b:2*b])
            t = tipo(s[b])
            assert di.setdefault(k,t) == t
            assert di.setdefault(h,tipo(s[0])) == tipo(s[0])
            assert decodifica(h,b,di[k]) == [(lee(v),*U(v)[1:]) for v in ruta[:b]]
    for b,di in tipos.items():
        print("Ancho",b,"marcas observadas en los dos primeros bloques",len(di),"de",4**b+1)


if __name__ == "__main__":
    general()
    recorrido()

