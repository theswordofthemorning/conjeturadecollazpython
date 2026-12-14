"""Primera fusión con techo 17n/2. Compara el reloj del pico con las visitas a un menor."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path

from control_coste import recuperar
from control_franjas import arista
from control_reinicios import paso


def piso(hasta):
    # Si ningún x_j baja de n, x_i/n ≤ S_i (1+1/(3n))^i.
    # El prefijo de Lean fuerza n ≥ 1989627. Se coteja el mayor S_i < 1.
    base = 3*1989627
    potencia = 1
    for i in range(1, hasta+1):
        while 3*potencia < 1 << i:
            potencia *= 3
        assert potencia*(base+1)**i < base**i << i


def contar(hasta):
    # Independiente de la fórmula simbólica. Se toma un representante por
    # (p,q,c) y se prueban sus dos extensiones con el mapa sobre enteros.
    actual = {(0, 0, 1): (0, 1, 1)}
    cuentas = Counter()
    for h in range(1, hasta+1):
        sig = {}
        for (p, q, _), (x, y, cuenta) in actual.items():
            for bit in (0, 1):
                a, b = x+bit*3**p, y+bit*3**q
                u, v = paso(a), paso(b)
                r, s = p+a % 2, q+b % 2
                if 3**r < 1 << h or 2*3**max(r, s) > 17 << h:
                    continue
                if r == s and u == v:
                    cuentas[h] += cuenta
                    continue
                if not 0 <= 1+r-s <= 4:
                    continue
                c = 3**(r-s)*v-u if r >= s else v-3*u
                assert c > 0
                if c > 28:
                    continue
                anterior = sig.get((r, s, c), (0, 0, 0))[2]
                sig[r, s, c] = u, v, anterior+cuenta
        actual = sig
    return cuentas


def palabras(hasta):
    # Se conservan los sufijos de éxito. No se fusionan las palabras al emitirlas.
    @lru_cache(None)
    def desde(z, c, i, p):
        if i == hasta:
            return ()
        finales = []
        for a in (0, 1):
            j, d = arista(z, c, a)
            r = p+a
            if not 0 <= j <= 4 or d > 28:
                continue
            if 3**r < 2 << i or 3**(r+int(j == 0)) > 17 << i:
                continue
            if j == 1 and d == 0:
                finales.append(str(a))
            else:
                assert d > 0
                finales.extend(str(a)+fin for fin in desde(j, d, i+1, r))
        return tuple(finales)
    return desde(1, 1, 0, 0)


@lru_cache(None)
def visita(n, h, x, p):
    # Tras j inversiones la clase visitante tiene origen m y paso 2^j 3^r.
    # El valor de n es el residuo a profundidad h, no el del plazo final.
    lista = [(x, p)]
    for j in range(min(h, 12)+1):
        sig = []
        for m, r in lista:
            if m < n and 3**r << j <= 1 << h:
                y = m
                for _ in range(j):
                    y = paso(y)
                assert 0 < m < n and y == x
                return j
            sig.append((2*m, r))
            if r and m % 3 == 2:
                sig.append(((2*m-1)//3, r-1))
        lista = sig
    return None


def medir(n, h):
    assert n % 2097152 == 1989627
    x, y = n, n+1
    p = q = 0
    pico, pendiente, fecha = n+1, Fraction(1), 0
    vuelta = visita_antes = None
    ultimas = ['', '']
    for i in range(1, h+1):
        if i > h-22:
            ultimas[0] += str(x % 2)
            ultimas[1] += str(y % 2)
        if i == h-21:
            assert y == 3*x+5 and 735*n <= 500*x <= 788*n
        p, q = p+x % 2, q+y % 2
        x, y = paso(x), paso(y)
        assert x >= n and 3**p >= 1 << i
        assert 2*max(x, y) <= 17*n and 2*3**max(p, q) <= 17 << i
        assert i == h or x != y
        if p == q and x+1 == y and vuelta is None:
            vuelta = i
        s = Fraction(3**max(p, q), 1 << i)
        assert (max(x, y) > pico) == (s > pendiente)
        if s > pendiente:
            pico, pendiente, fecha = max(x, y), s, i
        if visita_antes is None:
            t, r = divmod(n, 1 << i)
            j = visita(r, i, x-t*3**p, p)
            if j is not None:
                visita_antes = i
    assert x == y and p == q and vuelta == h-5
    assert ultimas == ['1101101101101101001101', '0110110110110110011100']
    assert (fecha == 16) == (65536*pico == 531441*n+2748341)
    assert visita_antes is not None and visita_antes < vuelta
    return h, fecha, visita_antes, vuelta


def prefijo_comun():
    # Una visita válida en la clase entera, por igualdad de términos y pendientes.
    def llegada(x, pasos, incremento):
        for _ in range(pasos):
            assert incremento % 2 == 0
            incremento = incremento//2 * 3**(x % 2)
            x = paso(x)
        return x, incremento

    assert 0 < 216935259 < 253647867 and 229582512 <= 2**28
    assert llegada(253647867, 28, 2**28) == llegada(216935259, 4, 229582512) == (366078251, 3**18)


def tabular(hasta, salida):
    piso(hasta)
    cuentas = contar(hasta)
    lista = palabras(hasta)
    assert Counter(map(len, lista)) == cuentas
    assert len(set(lista)) == len(lista)
    print('Primeras fusiones por plazo', sorted(cuentas.items()))
    datos = Counter()
    clases = set()
    for palabra in lista:
        n = recuperar(palabra)
        clases.add((len(palabra), n))
        datos[medir(n, len(palabra))] += 1
    assert len(clases) == len(lista)
    prefijo_comun()
    prefijos = Counter((h, n % 2**28) for h, n in clases)
    assert all(r == 253647867 for h, r in prefijos if h in (80, 88))
    print('Plazo y resto de 28 bits', sorted(prefijos.items()))
    print('Paridad izquierda a 23 pasos del final', sorted(Counter(w[-23] for w in lista).items()))
    orden = Counter()
    for (_, pico, visita_menor, _), cantidad in datos.items():
        orden[(pico > visita_menor)-(pico < visita_menor)] += cantidad
    print('Visita antes, a la vez y después del pico', orden[1], orden[0], orden[-1])
    print('H pico visita retorno clases')
    for clave, valor in sorted(datos.items()):
        print(*clave, valor)
    with salida.open('w', encoding='utf-8', newline='\n') as archivo:
        for h, total in sorted(cuentas.items()):
            for i in range(h+1):
                f = c = a = 0
                for (plazo, pico, menor, _), cantidad in datos.items():
                    if plazo == h:
                        f += cantidad*(menor <= i)
                        c += cantidad*(pico <= i)
                        a += cantidad*(max(menor, pico) <= i)
                fila = dict(serie='picos_vecinas', fecha='2026-12-14', indice=h, plazo=i,
                            total=total, formula=f, copa=c, ambas=a)
                print(json.dumps(fila, separators=(',', ':')), file=archivo)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--hasta', type=int, choices=range(1, 108), required=True)
    parser.add_argument('--salida', type=Path, required=True)
    args = parser.parse_args()
    tabular(args.hasta, args.salida)
