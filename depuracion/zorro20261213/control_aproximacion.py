"""Bloques de retorno alrededor de 256/27. Aritmética exacta en ambos lados."""
from argparse import ArgumentParser
from fractions import Fraction

from control_coste import recuperar
from control_reinicios import paso


ENTRADA = '1101101101011011'
SUBE = '0101101101101011011'
BAJA = '0101101101101011'
PUENTE = '011'
FINAL = '01011101110010110110111011001011011010'
FUSION = '110110110101101101011101110010110110110110110011101101101101101001101'
CRITICO = Fraction(256, 81)


def multiplicador(palabra):
    return Fraction(3**palabra.count('1'), 1 << len(palabra))


def origen(palabra, resto):
    r = recuperar(palabra)
    paso_binario = 1 << len(palabra)
    x = r+paso_binario*((resto-r)*pow(paso_binario, -1, 81) % 81)
    assert x % 81 == resto and x > 0
    return x


def antepasadas(x):
    # (sitio, j, a), con a inversiones impares entre las j realizadas.
    capa = [(x, 0)]
    yield x, 0, 0
    for j in range(1, 5):
        nueva = []
        for u, a in capa:
            nueva.append((2*u, a))
            if u % 3 == 2:
                nueva.append(((2*u-1)//3, a+1))
        capa = nueva
        for u, a in capa:
            yield u, j, a


def bloque(palabra, t):
    # Se miden pendientes respecto del izquierdo al comienzo del bloque.
    # La palabra fija el resto binario. El módulo 81 fija las inversas.
    inicio = x = origen(palabra, t)
    entrada = palabra == ENTRADA
    y = x+1 if entrada else 3*x+20
    p, q = 0, 0 if entrada else 1
    limites = []
    techos = []
    for i, bit in enumerate(palabra):
        assert x % 2 == int(bit)
        assert entrada and i == 0 or x+1 != y or p != q
        techos.append(Fraction(3**max(p, q), 1 << i))
        for u, j, a in antepasadas(x):
            umbral = Fraction((1 << i)*3**a, (1 << j)*3**p)
            if entrada and umbral == 1:
                assert u >= inicio
            limites.append((umbral, i, j))
        p, q = p+x % 2, q+y % 2
        x, y = paso(x), paso(y)
    if palabra == FINAL:
        assert q == p and y == x+1 and multiplicador(FINAL)*25 > 8
        assert Fraction(3**p, 1 << len(palabra)) < 3
        assert [v for v in limites if v[0] >= Fraction(25, 8)] == [(CRITICO, 12, 4)]
        assert techos[0] == 3 and max(techos[1:]) < 3
    else:
        assert q == p+1 and y == 3*x+20
        assert x % 81 == (44 if palabra == BAJA else 71)
    return max(limites)[0], max(techos), x % 81


def bloques():
    # El término constante de las doce primeras entradas de la salida
    # determina la ordenada de la recta de igualdad.
    constante = 0
    for i, bit in enumerate(FINAL[:12]):
        a = int(bit)
        constante = 3**a*constante+(a << i)
    assert FINAL[:12].count('1') == 7 and constante == 7994
    assert 27**2*20-constante+256*23 == 27*462
    assert multiplicador(SUBE)/multiplicador(BAJA) == Fraction(9, 8)
    assert Fraction(8, 3) < multiplicador(ENTRADA) < 3
    assert Fraction(8, 3) < CRITICO/multiplicador(PUENTE) < 3
    for palabra in (ENTRADA, SUBE, BAJA, PUENTE, FINAL):
        for t in ((0,) if palabra == ENTRADA else (44, 71)):
            l, u, r = bloque(palabra, t)
            if palabra == ENTRADA:
                assert l == 1 and u < 9
            elif palabra == FINAL:
                assert l == CRITICO and u == 3
            else:
                assert l <= Fraction(8, 3) and u <= 3
            print("Palabra, resto inicial, factor, suelo, techo, resto final",
                  palabra, t, multiplicador(palabra), l, u, r)
    # Desde el retorno se puede pedir una fusión sin aumentar el pico.
    x = recuperar(FUSION)
    y = x+1
    p = q = 0
    suelo, techo = [], []
    for i in range(len(FUSION)+1):
        w = multiplicador(FINAL)/(1 << i)
        suelo.append(w*3**p)
        techo.append(w*3**max(p, q))
        if i == len(FUSION):
            assert x == y and p == q == 44
            break
        assert x != y and x % 2 == int(FUSION[i])
        p, q = p+x % 2, q+y % 2
        x, y = paso(x), paso(y)
    assert len(FUSION) == 69 and 3*min(suelo) > 1 and max(techo) < 3
    print("Continuación, pasos, mínimo izquierdo, máximo común", FUSION, len(FUSION),
          min(suelo), max(techo))


def ejemplo(palabra, vueltas, lado, fusion):
    # A diferencia de los límites por pendientes, se comprueban aquí las
    # alturas físicas y todas las visitas de los enteros concretos.
    n = x = origen(palabra+fusion, 0)
    y = n+1
    p = q = 0
    pico = 0
    visitas = []
    j = len(palabra)-len(FINAL)
    for i, bit in enumerate(palabra):
        assert x >= n and x % 2 == int(bit)
        assert i == 0 or y != x+1 or p != q
        pico = max(pico, x, y)
        if i == j:
            alto = y
        for m, k, _ in antepasadas(x):
            if m < n:
                visitas.append((i, k, m))
        p, q = p+x % 2, q+y % 2
        x, y = paso(x), paso(y)
    assert p == q and y == x+1 and x >= n and y < pico == alto
    if lado < 0:
        (unica,) = visitas
        assert unica[:2] == (j+12, 4)
        assert 27*pico == 256*unica[2]+462 < 256*n+462
    else:
        assert not visitas and 27*pico > 256*n+462
    for bit in fusion:
        assert x != y and x % 2 == int(bit)
        p, q = p+x % 2, q+y % 2
        x, y = paso(x), paso(y)
        assert n <= x and max(x, y) < pico
    if fusion:
        assert x == y and p == q
    print("Vueltas, n, R, H, pico, visitas", vueltas, n, len(palabra),
          len(palabra)+len(fusion) if fusion else None, pico, visitas)


def aproximar(hasta):
    palabra = ENTRADA
    w = multiplicador(ENTRADA)
    mejores = {}
    for j in range(hasta+1):
        assert Fraction(8, 3) < w < 3
        v = w*multiplicador(PUENTE)
        if v > Fraction(25, 8):
            lado = 1 if v > CRITICO else -1
            error = abs(v-CRITICO)
            if lado not in mejores or error < mejores[lado][0]:
                mejores[lado] = error, palabra+PUENTE+FINAL, j
        bucle = SUBE if w*multiplicador(SUBE) < 3 else BAJA
        w *= multiplicador(bucle)
        palabra += bucle
    if hasta >= 11:
        assert set(mejores) == {-1, 1}
    for lado, (_, camino, j) in sorted(mejores.items()):
        ejemplo(camino, j, lado, '')
        ejemplo(camino, j, lado, FUSION)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--vueltas", type=int, required=True)
    args = parser.parse_args()
    if args.vueltas < 0:
        parser.error("Se requiere un número no negativo de vueltas")
    bloques()
    aproximar(args.vueltas)
