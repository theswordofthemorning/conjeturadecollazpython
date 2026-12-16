"""Contraste exacto de la barrera de reloj. Ninguna prueba física para todo h por censo."""
from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
import json


def orbita(n, plazo):
    valores = {n}
    pesos = [0]
    for _ in range(plazo):
        pesos.append(pesos[-1]+n % 2)
        n = (3*n+1)//2 if n % 2 else n//2
        valores.add(n)
    return valores, pesos


def estado(x, h):
    i, d = 2, 2
    for _ in range(h):
        if d % 2:
            u = (3*d+1)//2
            v = (d-3**(i-1))//2
            if i % 2:
                assert u % 4 or v % 4
            else:
                assert u % 2 != v % 2
            if x % 2:
                i, d = i-1, v
            else:
                i, d = i+1, u
        elif x % 2:
            d = (3*d+1-3**i)//2
        else:
            d //= 2
        if not i:
            return None
        x = (x//2 if x % 2 == 0 else (3*x+1)//2)
    return i, d, x


def valor(x, h):
    for _ in range(h):
        x = (x + (2*x+1)*(x % 2)) >> 1
    return x


def censo(h):
    plazo = h+h//5
    faltan = fuertes = escape = atipicos = otras = 0
    for k in range(2**h, 2**(h+1)):
        x = 9*k+8
        y = 9*x+2
        izq, a = orbita(x, plazo)
        der, b = orbita(y, plazo)
        no = izq.isdisjoint(der)
        faltan += no
        r = estado(x, h)
        assert (r is None) == any(s == 2+t for s, t in zip(a[:h+1], b[:h+1]))
        if r is None:
            continue
        i, d, z = r
        assert i == 2+b[h]-a[h] and z == valor(x, h)
        assert valor(y, h) == 3**i*z+d
        if i <= h//5:
            continue
        fuertes += 1
        assert all(s < 2+t for s, t in zip(a, b))
        if 4*min(a[h], b[h]) < h:
            atipicos += 1
            otras += not no
        elif not no:
            escape += 1
    return h, plazo, 2**h, faltan, fuertes, atipicos, escape, otras


def constantes():
    p = F(15, 16)
    q = 1-p
    deriva = p-q
    objetivo = F(2001, 10000)
    cambios = F(228, 1000)
    espera = F(9, 2)-q*F(2+3, 2)
    perdida = espera*objetivo/deriva+(q/p)**2
    assert perdida < F(499, 500) and deriva*cambios < objetivo
    assert 15**100 < 2**391
    coste = F(391, 200)*(cambios+objetivo)-3*cambios
    assert 1-coste > F(847, 1000)
    assert 2**14 < 3**9 and 2**4 < 3**3
    print('espera, reserva límite, exponente tras el coste')
    print(espera, 1-perdida, 1-coste)


def main():
    p = ArgumentParser()
    p.add_argument('--alturas', type=int, nargs='+', required=True)
    p.add_argument('--cruce', type=Path)
    args = p.parse_args()
    assert min(args.alturas) >= 1
    constantes()
    print('h H total sin_reunión margen atípicos reunión_con_margen_y_pesos_típicos reunión_con_margen_y_pesos_atípicos')
    filas = []
    for h in args.alturas:
        datos = censo(h)
        print(*datos, flush=True)
        h, plazo, total, faltan, fuertes, _, escape, otras = datos
        filas.append(dict(serie='plazo_quinto', fecha='2026-12-15', indice=h, plazo=plazo,
                          total=total, formula=fuertes, copa=faltan, ambas=fuertes-escape-otras))
    if args.cruce:
        args.cruce.write_text(''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in filas),
                              encoding='utf8')


if __name__ == '__main__':
    main()
