"""Primera fusión de dos positivos consecutivos. Tiempo y peso comunes."""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import product


def paso(x):
    return x//2 if x % 2 == 0 else (3*x+1)//2


def fisico(r, plazo):
    x, y = r, r+1
    p = q = dobles = mixtos = 0
    retorno = baja = None
    for i in range(1, plazo+1):
        dobles += x % 2 == y % 2 == 0
        mixtos += (x-y) % 2
        p += x % 2
        q += y % 2
        x, y = paso(x), paso(y)
        if x < r and baja is None:
            baja = i
        if p == q and abs(x-y) == 1 and retorno is None:
            retorno = i
        if x == y:
            break
    return i, x, y, p, q, dobles, mixtos, retorno, baja


def avanzar(k, c):
    # Se omite la transición 00. En el piso cero se ordena por tamaño.
    if c % 2 == 0:
        yield k, (3*c+1-3**k)//2
    else:
        yield k+1, (3*c+1)//2
        if k == 0:
            yield 1, (1-3*c)//2
        elif k == 1:
            yield 0, abs(c-1)//2
        else:
            yield k-1, (c-3**(k-1))//2


def padres(k, c):
    # Inversión algebraica de cada arista permitida, con multiplicidad.
    p = 3**k
    if (2*c+p-1) % 3 == 0:
        yield k, (2*c+p-1)//3
    if k and (2*c-1) % 3 == 0:
        j = (2*c-1)//3
        yield k-1, abs(j) if k == 1 else j
    yield k+1, 2*c+p
    if k == 0:
        yield 1, 1-2*c


def cruzar(inicio, destino, corte, plazo, cabras):
    # Número de caminos por longitud hasta el destino sin pasar por absorción.
    actual = Counter({inicio: 1})
    cuentas = []
    for _ in range(corte):
        cuentas.append(actual[destino])
        nuevos = Counter()
        for estado, cantidad in actual.items():
            for hijo in avanzar(*estado):
                if hijo != (0, 0):
                    nuevos[hijo] += cantidad
        actual = nuevos
    atras = Counter({destino: 1})
    for i in range(corte, plazo+1):
        cuentas.append(sum(actual[estado]*cantidad for estado, cantidad in atras.items()))
        if i == plazo:
            break
        nuevos = Counter()
        for estado, cantidad in atras.items():
            for k, c in padres(*estado):
                if cabras and k and c % 3 == 0:
                    continue
                if (k, c) != (0, 0):
                    nuevos[k, c] += cantidad
        atras = nuevos
    print("Corte", corte, "Cabras", cabras, "estados", len(actual), len(atras))
    return cuentas


def hasta_un_doble(plazo):
    actual = Counter({(0, 1, 0): 1})
    salidas = Counter()
    for i in range(1, plazo+1):
        nuevos = Counter()
        for (k, c, d), cantidad in actual.items():
            for a, b in avanzar(k, c):
                if (a, b) == (0, 0):
                    salidas[i, d] += cantidad
                else:
                    nuevos[a, b, d] += cantidad
            if c % 2 == 0 and d == 0:
                nuevos[k, c//2, 1] += cantidad
        actual = nuevos
    return salidas


def control_directo(profundidad, salidas):
    for h in range(1, profundidad+1):
        conteo = Counter()
        extremos = {}
        for r in range(1, 2**h+1):
            i, x, y, p, q, d, m, _, _ = fisico(r, h)
            if i == h and x == y and p == q:
                assert m % 2 == 0 and p == h-m//2-d
                conteo[d] += 1
                extremos.setdefault(m//2, []).append(p)
        for d in (0, 1):
            assert conteo[d] == salidas[h, d]
        if h >= 3 and h <= 26:
            assert set(extremos) == set(range(1, (h-1)//2+1))
            for m, pesos in extremos.items():
                assert max(pesos) == h-m-1 and pesos.count(max(pesos)) == 1
    print("Censo físico independiente hasta", profundidad)


# r, longitud, peso, menor de los dos destinos, orden invertido o fusión
CORTO = (1, 2, 1, 1, 1)
LARGO = (1513982993104891, 51, 35, 33638384699339848, -1)
FINAL = (264810192172307783, 58, 39, 3723264435858656327, 0)


def componer(instrucciones):
    # r+2^h u llega al par cuyo mínimo es a+3^s u. Se impone el próximo r.
    r, h, s, a = 0, 0, 0, 0
    for b, j, w, z, _ in instrucciones:
        u = ((b-a)*pow(3, -s, 1 << j)) % (1 << j)
        r += (1 << h)*u
        a = z + 3**w*((a+3**s*u-b) >> j)
        h += j
        s += w
    i, x, y, p, q, d, m, _, _ = fisico(r, h)
    assert (i, x, y, p, q, d) == (h, a, a, s, s, 0)
    assert s == h-m//2
    return r, h, s


def controles():
    for r, h, s, a, signo in (CORTO, LARGO, FINAL):
        for u in (0, 1, 7, 101):
            datos = fisico(r+(u << h), h)
            i, x, y, p, q, d, m, vuelta, baja = datos
            assert (i, min(x, y), y-x, p, q, d) == (h, a+3**s*u, signo, s, s, 0)
            if signo:
                assert vuelta == h
            if u == 0:
                print("Clase", r, "datos", datos)
    for pares in range(4):
        for largos in range(pares+1):
            bloques = [LARGO]*(2*largos)+[CORTO]*(51*(pares-largos))+[FINAL]
            r, h, s = componer(bloques)
            assert (h, s) == (58+102*pares, 39+51*pares+19*largos)
    clases = set()
    for a, b in product((0, 1), repeat=2):
        bloques = ([LARGO]*2 if a else [CORTO]*51) + ([LARGO]*2 if b else [CORTO]*51)
        r, h, s = componer(bloques + [FINAL])
        clases.add(r)
        assert h == 262 and s == 141+19*(a+b)
        assert (3**s < 2**h) == (a+b < 2)
        vuelta = fisico(r, h)[7]
        assert vuelta == (51 if a else 2)
        print("Tablero", a, b, "r", r, "peso", s, "retorno", vuelta)
    assert len(clases) == 4
    for j in (10, 11):
        pendiente = Fraction(3**(35+j), 2**(51+2*j))
        assert (pendiente > 1) == (j == 10)
        print("Retorno largo y", j, "cortos, pendiente", pendiente)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--directo', type=int, required=True)
    parser.add_argument('--cortes', nargs=2, type=int, required=True)
    args = parser.parse_args()
    if not 1 <= args.directo <= 27 or not all(1 <= c <= 49 for c in args.cortes):
        parser.error("Directo entre 1 y 27, cortes entre 1 y 49")
    controles()
    salidas = hasta_un_doble(27)
    control_directo(args.directo, salidas)
    assert all(salidas[h, 1] == (h-1)//2 for h in range(1, 27))
    assert salidas[27, 1] == 14
    print("Un 00, pasos 1 a 27:", [salidas[h, 1] for h in range(1, 28)])
    for indice, corte in enumerate(args.cortes):
        fusiones = cruzar((0, 1), (1, 1), corte, 60, bool(indice))
        assert fusiones == [0]*57 + [1, 0, 3, 3]
        vueltas = cruzar((2, -1), (0, 1), corte, 49, bool(indice))
        assert not any(vueltas[:49]) and vueltas[49]
        print("Fusiones sin 00 hasta 61:", [(i+1, n) for i, n in enumerate(fusiones) if n])
        print("Primer retorno sin 00 distinto de Gatas, paso 51:", vueltas[49])
