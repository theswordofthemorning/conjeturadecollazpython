"""Comparar los dos conteos y someter los extremos al test de visita."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir
from intervaloVisita import salto, visita
from palabrasAisladas import cuentas, racha
from renovacionAislada import calcular
from separarVisitas import alzar


def corta(bits, b, w, a):
    limite = 3**(b+2) >> (b+2)
    c = 0
    while limite > 1:
        limite //= 2
        c += 1
    padres = Counter({(16-w, a): 1})
    for _ in range(bits):
        nuevos = Counter()
        for (pares, n), m in padres.items():
            nuevos[pares, n+1] += m
            if 2**(n+pares+c) < 3**n:
                nuevos[pares+1, 0] += m
        padres = nuevos
    return max(p+w-16 for p, _ in padres), sum(padres.values())


def ultimos(l, b, w, a):
    u = b+2
    s = 16-w+(3**u).bit_length()-1-u
    bits = []
    while len(bits) < l:
        i = max(0, racha(s)-a)
        if i+len(bits) >= l:
            bits += [1]*(l-len(bits))
        else:
            bits += [1]*i+[0]
        a = 0
        s += 1
    return bits


def verificar(op):
    cabeceras = {}
    for f in leer(op.tabla):
        a, w, z = (f[k] for k in ('representante', 'peso16', 'destino16'))
        i = max(i for i in range(w+1)
                if 2**(16-i) <= 3**(w-i) and (z+1) % 3**i == 0)
        cabeceras.setdefault((w, i), f)
    verificaciones, saldos = [], []
    n = 0
    for b in range(15):
        filas = [f for f in leer(op.grupos) if f['nivel'] == b]
        assert len(filas) == len(cabeceras) and sum(f['padres'] for f in filas) == 6800
        minimo = min(f['palabras'] for f in filas)
        dificil = 0
        for q in filas:
            w, a = q['peso'], q['descuento']
            for k in range(op.bordes+1):
                g = cuentas(k, b+2, w, a)
                assert g == calcular(k, b, w, a) and g[2:] == corta(k, b, w, a)
                n += 1
            if w == 16:
                dificil = q['palabras']
            if b not in (0, 14):
                continue
            f = cabeceras[w, a]
            bits = ultimos(op.bits, b, w, a)
            assert bits.count(0) == q['ceros']
            x, j, z, v = alzar(f['representante'], 16, f['destino16'], w, b+2, bits)
            assert j == 16+op.bits and (z, v) == salto(x, j)
            assert x % (3**(b+2) << 16) == f['representante'] % (3**(b+2) << 16)
            assert z % 3 != 0
            for sitio, peso in ((z, v), (3*z+z % 3, v+1)):
                assert visita(x, sitio, peso+b+2) is None
            verificaciones.append((f['padre'], b, w, a, x, v, z))
        comunes = cuentas(op.bits, b+2, 11, 0)[-1]
        assert minimo == comunes and dificil >= minimo
        total = sum(f['palabras']*f['padres'] for f in filas)
        saldos.append((b, minimo, dificil, total))
    escribir(op.salida/'bordes.csv', 'padre nivel peso16 descuento origen peso destino', verificaciones)
    escribir(op.salida/'resumen.csv', 'nivel todas cabecera65535 suma', saldos)
    print(n, 'posiciones de borde y', len(verificaciones), 'representantes contrastados')
    print(saldos[0], saldos[-1])


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for campo in ('tabla', 'grupos', 'salida'):
        p.add_argument('--'+campo, type=Path, required=True)
    for campo in ('bits', 'bordes'):
        p.add_argument('--'+campo, type=int, required=True)
    verificar(p.parse_args())
