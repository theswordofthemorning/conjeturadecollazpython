"""Cruce independiente desde T^16 y por el complemento de la salida PP."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path

from verificar_bloques import avanza
from verificar_copa_radios import libre, reunir
from verificar_desplazados import codigos, encuentros


def leer(ruta, nombre):
    return map(json.loads, (ruta/(nombre+'_20261215.jsonl')).read_text().splitlines())


def largos(x, d, l, plena):
    # Usar el resto de X y quitar PI. Se cuentan palabras de 36 cifras.
    X = x%(1 << l)+(1 << 36)
    y, w = avanza(X, l)

    def casos(j, r):
        z = X+(r << l)
        a, s = avanza(z, l+j)
        b, p = avanza(z+d, l+j)
        return reunir(a, b, 3**s, 3**p, 36-l-j)

    libres = Fraction(casos(0, 0))
    if not plena:
        for a in range(35-l):
            r = (3**(a+1)*2**a-y-1)*pow(3, -w, 4 << a)%(4 << a)
            assert avanza(X+(r << l), l+a)[0]%4 == 2
            libres -= casos(a+2, r)
        r = (-(y+1)*pow(3, -w, 1 << (35-l)))%(1 << (35-l))
        libres -= Fraction(casos(35-l, r), 2)
    return libres/(1 << (36-l))


def cortos(x, l, plena, tabla, pasos, niveles, votos, pip):
    s = ((x+1)&-(x+1)).bit_length()-1
    assert s < l
    J = max(21, l, 21+s if niveles%(1 << s) else 0, 26 if pip else 0)
    mapa = 0
    for d in pasos:
        mapa |= tabla[d]
    mascara = mapa.to_bytes(1 << 18, 'little')
    suma = 0
    for z in range(x%(1 << l), 1 << J, 1 << l):
        W = (3**s*((z+1) >> s))%(1 << 21)
        radio = (mascara[(z%(1 << 21))//8] >> (z%8)) & 1
        ocho = int(votos[W//2]) & niveles & ((1 << s)-1)
        extra = 0
        if pip:
            assert z%16 == 2 and avanza(z, 4)[0]%4 == 1
            Y = (avanza(z, 5)[0]+1)%(1 << 21)
            assert Y%4 == 3
            extra = int(votos[Y//2]) & 3
        if not (radio or ocho or extra):
            continue
        if plena:
            suma += 2
        else:
            a = avanza(z, l)[0]+1
            i = (a & -a).bit_length()-1
            if i+2 > J-l:
                suma += 1
            else:
                suma += 2*int((a >> i)%4 == pow(3, i, 4))
    return Fraction(suma, 2 << (J-l))


def verificar(ruta):
    muestras = {(n%(9 << (h-2)), h-2) for _, _, h, n, _, _, _, a, b in
                leer(ruta, 'minimos_extremos') if a and b}
    assert len(muestras) == 30
    votos = codigos()
    tabla = encuentros(21, 128)
    largos_por_padre = {r: (b, k, f[1]) for r, _, _, b, k, _, f, _ in leer(ruta, 'radios_minimos')}
    cortos_por_padre = {r: [v[0] for v in pasos] for r, _, _, pasos in leer(ruta, 'desplazados')}
    ocho = {r: sum(1 << i for i, v in enumerate(f) if v) for r, *f in leer(ruta, 'vecinos')}
    total = Fraction(0)
    grupos = Counter()
    for r, h, n, m, c, plena, propia, solape in leer(ruta, 'treinta_calendarios'):
        muestras.remove((n, h))
        x, w = avanza(n, 16)
        l = h-16
        assert n%589824 == r and c == 9*m-8*n
        assert plena == (avanza(n, h)[0] < avanza(m, h+3)[0] or r == 173503)
        assert propia == 1 << (41-l-(not plena))
        if r == 578671:
            cruce = 1
        elif r in largos_por_padre and libre(x, *largos_por_padre[r][:2]):
            cruce = largos(x, largos_por_padre[r][-1], l, plena)
        else:
            cruce = cortos(x, l, plena, tabla, cortos_por_padre[r], ocho[r], votos, w == 11 and x%8 == 2)
        assert solape == cruce*(1 << (41-l)), (r, n, solape, cruce)
        grupos[c%9, 0] += propia
        grupos[c%9, 1] += solape
        total += (Fraction(1+plena, 2)-cruce)/(6800 << l)
    assert not muestras
    for g in leer(ruta, 'cruce_treinta_calendarios'):
        assert g['copa'] == grupos.pop((g['indice'], 0))
        assert g['ambas'] == grupos.pop((g['indice'], 1))
        assert Fraction(g['formula'], g['total']) == Fraction(88272013746279, 233646220902400)
    assert not grupos
    print('Coinciden las 30 filas y los cinco cruces. Aumento en los 6800 padres', total)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta', required=True, type=Path)
    verificar(parser.parse_args().ruta)
