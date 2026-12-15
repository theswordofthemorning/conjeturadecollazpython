"""Umbral del visitante de uno, dos o tres pasos antes del primer retorno."""
from argparse import ArgumentParser
from fractions import Fraction

from control_aproximacion import ENTRADA, SUBE, multiplicador
from control_coste import recuperar
from control_reinicios import paso


C = '010111011101101100101011011'
SALIDA = '010111011100101101101101101110010110110110111100101101101101101101001101'
LIMITE = Fraction(2048, 729)


def origen(palabra, resto):
    x = recuperar(palabra)
    s = 1 << len(palabra)
    return x+s*((resto-x)*pow(s, -1, 27) % 27)


def inversas(x):
    capa = [(x, 1)]
    for j in range(4):
        nueva = []
        for u, potencia in capa:
            yield u, j, Fraction(potencia, 2**j)
            nueva.append((2*u, potencia))
            if u % 3 == 2:
                nueva.append(((2*u-1)//3, 3*potencia))
        capa = nueva


def bloque(palabra):
    entrada = palabra == ENTRADA
    n = x = origen(palabra, 0 if entrada else 17)
    y = x+1 if entrada else 3*x+20
    p, q = 0, 0 if entrada else 1
    alturas, requisitos = [], []
    retorno = None
    for i, bit in enumerate(palabra):
        assert x != y and x % 2 == int(bit)
        if i and x+1 == y and p == q:
            assert retorno is None
            retorno = i
        s = Fraction(3**p, 1 << i)
        alturas.append(Fraction(3**max(p, q), 1 << i))
        for m, j, g in inversas(x):
            if retorno and j:
                continue
            if entrada and s == g:
                assert m >= n
            requisitos.append((g/s, i, j, m))
        p, q = p+x % 2, q+y % 2
        x, y = paso(x), paso(y)
    l = max(requisitos)[0]
    u = max(alturas)
    if palabra == SALIDA:
        assert (len(palabra), retorno) == (72, 67)
        assert x == y and p == q and LIMITE*multiplicador(palabra) > 1
        assert l == LIMITE and alturas[0] == 3 and max(alturas[1:]) < 3
        empates = [(i, j, m) for w, i, j, m in requisitos if w == l]
        m = empates[0][2]
        assert empates == [(11+j, j, m) for j in (1, 2, 3)]
        assert 2048*m+2878 == 243*(3*n+20)
        print("Empates de la salida", [(i, j) for i, j, _ in empates])
    else:
        assert retorno is None and q == p+1 and y == 3*x+20 and x % 27 == 17
        if entrada:
            assert l == 1 and u < 8
        else:
            assert l == Fraction(8, 3) and u == 3
    print("Bloque, longitud, factor, mínimo de entrada, techo",
          palabra, len(palabra), multiplicador(palabra), l, u)


def ejemplo(prefijo, vueltas, lado):
    palabra = prefijo+SALIDA
    n = x = origen(palabra, 0)
    y = n+1
    p = q = 0
    k = len(prefijo)
    pico = 0
    retornos, visitas = [], []
    for i in range(len(palabra)+1):
        assert x >= n
        if max(x, y) > pico:
            pico = max(x, y)
            fecha = i
        if i and x+1 == y and p == q:
            retornos.append(i)
        if not retornos:
            for m, j, _ in inversas(x):
                if m < n:
                    visitas.append((i, j, m))
        if i == len(palabra):
            assert x == y and p == q
            break
        assert x != y and x % 2 == int(palabra[i])
        p, q = p+x % 2, q+y % 2
        x, y = paso(x), paso(y)
    assert retornos == [k+67] and fecha == k
    if lado < 0:
        m = visitas[0][2]
        assert visitas == [(k+11+j, j, m) for j in (1, 2, 3)]
        assert 243*pico == 2048*m+2878 < 2048*n+2878
    else:
        assert not visitas and 243*pico > 2048*n+2878
    print("Vueltas, n, R, H, M, visitantes distintos", vueltas, n,
          retornos[0], len(palabra), pico, sorted({m for _, _, m in visitas}))


def comprobar(vueltas):
    a, c = multiplicador(SUBE), multiplicador(C)
    bajo = Fraction(8, 3)
    assert a/c == LIMITE/bajo == Fraction(256, 243)
    assert bajo < multiplicador(ENTRADA) < LIMITE
    for palabra in (ENTRADA, SUBE, C, SALIDA):
        bloque(palabra)
    prefijo = ENTRADA
    w = multiplicador(prefijo)
    mejor = {}
    for i in range(1, vueltas+1):
        for palabra in (SUBE, C):
            v = w*multiplicador(palabra)
            lado = 1 if v > LIMITE else -1
            if v > w and (lado not in mejor or abs(v-LIMITE) < mejor[lado][0]):
                mejor[lado] = abs(v-LIMITE), prefijo+palabra, i
        bloque_actual = SUBE if w*a < LIMITE else C
        prefijo += bloque_actual
        w *= multiplicador(bloque_actual)
        assert bajo < w < LIMITE
    assert set(mejor) == {-1, 1}
    for lado, (_, palabra, i) in sorted(mejor.items()):
        ejemplo(palabra, i, lado)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--vueltas', type=int, required=True)
    args = parser.parse_args()
    if args.vueltas < 3:
        parser.error('Se necesitan tres vueltas para comprobar los dos lados')
    comprobar(args.vueltas)
