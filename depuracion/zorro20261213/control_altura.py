"""Cota de altura para vecinos y fórmula exacta de los grupos de tres plazos."""
from argparse import ArgumentParser
from fractions import Fraction
import json
from pathlib import Path

from control_reinicios import paso
from control_coste import recuperar, ruta
from control_umbral import CAJAS, PAR, FIN, comun

INICIO = (1, 11, 2, False)
SUBE, BAJA = '101', '11011100'
SALIDA = '01010'
LIMITE = Fraction(32, 9)


def con_retorno():
    n, h = 70170707239390476756737019, 88
    x, y = n, n+1
    p = q = 0
    retornos = []
    maximo = Fraction(1)
    altura = 0
    for i in range(1, h+1):
        p, q = p+x % 2, q+y % 2
        x, y = paso(x), paso(y)
        assert 3**p >= 1 << i and x >= n
        assert i == h or x != y
        maximo = max(maximo, Fraction(3**max(p, q), 1 << i))
        altura = max(altura, x, y)
        if p == q and abs(x-y) == 1:
            retornos.append((i, x >= 2*n))
    assert x == y and p == q and retornos == [(83, True)]
    assert maximo == Fraction(3**12, 2**16) < Fraction(811, 100)
    assert 100*altura < 811*n
    print('con retorno, h n retornos máximo de pendiente', h, n, retornos, maximo)


def recorrer(g, e, palabra):
    s, bajo, alto = Fraction(1), Fraction(1), Fraction(3)
    for bit in palabra:
        e, = (w for w, a in g[e] if a == int(bit))
        s *= Fraction(3**int(bit), 2)
        bajo = min(bajo, s)
        alto = max(alto, s*(1 if e[3] else 3**e[0]))
    return e, s, bajo, alto


def terminal(g):
    e = FIN
    cadena = ''
    while e != INICIO:
        (padre, bit), = ((v, a) for v in g for w, a in g[v] if w == e and v != w)
        cadena = str(bit)+cadena
        e = padre
    assert cadena == SALIDA+'01'
    assert [(e, i) for e in g for w, i in g[e] if w == e] == [((1, 2, 1, False), 1)]
    for bucle in (SUBE, BAJA):
        w, factor, piso, techo = recorrer(g, INICIO, bucle)
        assert w == INICIO
        print('bucle factor piso techo', bucle, factor, piso, techo)
    for l in range(2, 5):
        w, _, piso, techo = recorrer(g, INICIO, SALIDA+'1'*l+'01')
        assert w == FIN and piso == Fraction(9, 32) and techo == Fraction(9, 2)
    assert 3**8 > 2**5 and 3**19 > 2**30
    assert 3**6309 < 2**10000 < 3**6310
    for paso in range(1, 12):
        p = (paso*6309)//10000
        assert 10000*p < paso*6309 < paso*6310 < 10000*(p+1)
        if paso not in (8, 11):
            # Tanto la distancia al entero inferior como al superior son >= 2-3α.
            assert 2**(paso+3) >= 3**(p+2)
            assert (3**(p-1) if p else Fraction(1, 3)) >= Fraction(2)**(paso-3)
    assert 2**8 > 3**5 and 2**11 < 3**7


def candidato(t):
    p = 0
    potencia = 1
    while potencia <= 1 << t:
        p += 1
        potencia *= 3
    if 8*potencia <= 9 << t:
        return p
    return None


def construir(prefijo, t, p, l):
    j, m = len(prefijo), prefijo.count('1')
    a = 8*(p-m-2)-5*(t-j-5)
    b = 2*(t-j-5)-3*(p-m-2)
    assert a >= 0 and b >= 0
    w = Fraction(3**m, 2**j)
    tramos = []
    while a or b:
        assert Fraction(4, 3) <= w < 4
        if a and (not b or w < LIMITE):
            tramos.append(SUBE)
            w *= Fraction(9, 8)
            a -= 1
        else:
            tramos.append(BAJA)
            w *= Fraction(243, 256)
            b -= 1
    assert LIMITE <= w < 4
    palabra = prefijo+''.join(tramos)+SALIDA+'1'*l+'01'
    h = len(palabra)
    assert h == t+l+2 and palabra[:t].count('1') == p
    n = recuperar(palabra)
    camino = list(ruta(n, h))
    assert min(f[1] for f in camino) >= 1
    pico = max(max(f[1:3]) for f in camino)
    assert pico == Fraction(16*3**p, 2**t)
    x, y = n, n+1
    for i in range(1, t+1):
        x, y = paso(x), paso(y)
        if i == t-4:
            anterior = y
    assert anterior == 16*x+10
    return n, pico, max(abs(f[0][1]) for f in camino), camino[-1][0][2]


def tabular(g, prefijo, hasta):
    # Para cada peso y estado se conserva simultáneamente el mínimo de pico
    # sobre los caminos con F y el número de caminos que además caben en 18.
    j, m = len(prefijo), prefijo.count('1')
    x = recuperar(prefijo)
    y, a, b = x+1, 0, 0
    pico_inicial = Fraction(1)
    for i, bit in enumerate(prefijo, 1):
        assert x % 2 == int(bit)
        a, b = a+x % 2, b+y % 2
        x, y = paso(x), paso(y)
        assert 3**a >= 1 << i
        pico_inicial = max(pico_inicial, Fraction(3**max(a, b), 2**i))
    assert (a, b, y-x) == (m, m, 7) and pico_inicial < 16
    actual = {(PAR, m): (pico_inicial, 1)}
    for h in range(j+1, hasta+1):
        sig = {}
        for (e, p), (pico, cuenta) in actual.items():
            for w, a in g[e]:
                s = Fraction(3**(p+a), 2**h)
                cima = s*(1 if w[3] else 3**w[0])
                if s < 1 or cima > 18:
                    continue
                clave = w, p+a
                anterior, n = sig.get(clave, (19, 0))
                sig[clave] = min(anterior, max(cima, pico)), n+cuenta
        datos = [(valor, n) for (e, _), (valor, n) in sig.items() if e == FIN]
        yield h, min((v for v, _ in datos), default=None), sum(n for _, n in datos)
        actual = sig


def independiente(cota, dobles, hasta):
    # Crecer desde n=1 mod 2 sin tabla inversa ni prefijo obligatorio.
    # Guardar un representante físico por estado orientado y pesos.
    actual = [(2, 1, 1, 0, 0, True, 1)]
    for h in range(2, hasta+1):
        final = ambos = 0
        sig = {}
        for x, y, p, q, d, cabe, numero in actual:
            for bit in (0, 1):
                u, v = x+bit*3**p, y+bit*3**q
                i, j = p+u % 2, q+v % 2
                m = d+int(u % 2 == v % 2 == 0)
                k = abs(i-j)
                if m > dobles or k > 2 or 3**i < 1 << h:
                    continue
                a, b = paso(u), paso(v)
                c = a-3**k*b if i > j else b-3**k*a if j > i else abs(a-b)
                if abs(c) > cota or (not k and c == 1):
                    continue
                ok = cabe and 3**max(i, j) <= 18 << h
                if not k and not c:
                    final += numero
                    ambos += numero*ok
                    continue
                clave = i, j, c, (i, a) > (j, b), m, ok
                previo = sig.get(clave)
                sig[clave] = a, b, i, j, m, ok, numero+(previo[-1] if previo else 0)
        actual = sig.values()
        yield h, final, ambos


def medir(hasta, tabla):
    con_retorno()
    a, b, g = comun()
    terminal(g)
    tabla18 = {(r['indice'], r['plazo']): r['ambas'] for r in tabla if r['serie'] == 'siete_18'}
    totales = {(r['indice'], r['plazo']): r['formula'] for r in tabla if r['serie'] == 'siete_18'}
    for prefijo, ficha, inicio in zip([a, b], CAJAS, [55, 47]):
        cota, d, _, j, _, _ = ficha
        for h, f, ambas in independiente(cota, d, 90):
            assert f == totales.get((cota, h-j), 0)
            assert ambas == tabla18.get((cota, h-j), 0)
        relojes, previstos = [], {}
        for t in range(inicio, hasta-3):
            p = candidato(t)
            if p is None:
                continue
            relojes.append(t)
            for l in range(2, 5):
                h = t+l+2
                n, pico, pared, dobles = construir(prefijo+'0', t, p, l)
                assert pared == cota and dobles == d and h not in previstos
                previstos[h] = pico
        assert {v-u for u, v in zip(relojes, relojes[1:])} == {8, 11}
        cuentas = {}
        for h, minimo, cuenta in tabular(g, prefijo, hasta):
            assert minimo == previstos.get(h)
            if (cota, h-j) in tabla18:
                assert tabla18[cota, h-j] == cuenta
            cuentas[h] = cuenta
        for t in relojes:
            if t+6 <= hasta:
                assert cuentas[t+4] == cuentas[t+5] == cuentas[t+6] > 0
        print('cota, t admitidos hasta H', cota, hasta, relojes)
        print('primeras ternas, H inicial, cantidad por fecha, pico')
        for t in relojes[:6]:
            print(t+4, cuentas[t+4], previstos[t+4])
        # Primer ejemplo de esta lista con máximo entre 16 y 16,001.
        t = next(i for i in range(inicio, 2001) if candidato(i) is not None
                 and 16000*3**candidato(i) < 16001 << i)
        n, pico, pared, dobles = construir(prefijo+'0', t, candidato(t), 2)
        assert 16 < pico < Fraction(16001, 1000) and pared == cota and dobles == d
        print('pico <16,001, H p bits de n', t+4, candidato(t), n.bit_length())


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--hasta', required=True, type=int, choices=range(100, 501))
    parser.add_argument('--tabla', required=True, type=Path)
    args = parser.parse_args()
    medir(args.hasta, [json.loads(l) for l in args.tabla.read_text(encoding='utf-8').splitlines()])
