"""Cotejar las dos metas por rama con el árbol de visitantes de cada sitio."""
import argparse
import hashlib
import json
from collections import Counter, defaultdict
from math import gcd
from pathlib import Path

PLAZO = 24


def paso(n):
    return n//2 if n % 2 == 0 else (3*n+1)//2


def orbita(a, n):
    sitios = [a]
    for _ in range(n):
        sitios.append(paso(sitios[-1]))
    return sitios


def rama(k):
    y = 81*k+21
    s = (y & -y).bit_length()-1
    return s, (3**s*(y >> s)) % 4


def huella(ruta):
    return hashlib.sha256(ruta.read_bytes()).hexdigest()


def hojas(f, w):
    """Inversión simbólica sin las podas de tamaño de Lean."""
    u, r, limite = (2, 1, 22) if f == 1 else (1, 0, 21)
    a, b = (81, 51) if f == 1 else (162, 42)
    pila = [(0, a*3**w, b*3**w-w-1, 1, 0)]
    while pila:
        d, a, b, g, c = pila.pop()
        if (b-c) % gcd(a, g):
            continue
        for escala, origen in ((9, 2), (81, 20)):
            divisor = gcd(a, g*escala)
            resto = c+g*origen-b
            if resto % divisor:
                continue
            modulo = g*escala//divisor
            t = (resto//divisor*pow(a//divisor, -1, modulo)) % modulo
            yield d, u*t+r, u*modulo, a, b, g, c, escala, origen
        if d < limite:
            pila.append((d+1, 2*a, 2*b, g, 2*c))
            pila.append((d+1, 2*a, 2*b, 3*g, 2*c+g))


def calcular(inicio):
    entradas = set()
    for k in range(inicio+(19-inicio) % 32, 2*inicio, 32):
        entradas.add((k, 3, 1, 0, 81*(27*(k//32)+16)+20))
    for f in (1, 3):
        for w in (0, 1):
            u = 2 if f == 1 else 1
            for d, base, periodo, a, b, g, c, escala, origen in hojas(f, w):
                if a*(inicio//u)+b > g*(escala*(2*inicio-1)+origen)+c:
                    continue
                for k in range(inicio+(base-inicio) % periodo, 2*inicio, periodo):
                    if k % 32 == 19:
                        continue
                    s, residuo = rama(k)
                    i = s-1 if f == 1 else s+1
                    j = i+d+2
                    if residuo != f or i < w or j > PLAZO:
                        continue
                    sitio, resto = divmod(a*(k//u)+b-c, g)
                    assert resto == 0 and (sitio-origen) % escala == 0
                    l = (sitio-origen)//escala
                    if 0 <= l <= k-(escala == 81):
                        entradas.add((k, s, f, j, sitio))
    return sorted(entradas)


def franja(h, archivo):
    entradas = calcular(2**h)
    datos = [tuple(map(int, fila.split())) for fila in archivo.read_text().splitlines()]
    assert [fila[:5] for fila in datos] == entradas
    minimos = {}
    primeras = set()
    for k, s, f, j, a, i in datos:
        assert 0 <= i <= s+2 <= PLAZO and rama(k) == (s, f)
        y = orbita(81*k+20, s+2)
        visita = orbita(a, j)
        assert y[-1] == visita[-1] and (not j or y[-2] != visita[-2])
        if j:
            borde, modulo, resto = (13, 4374, 849) if f == 1 else (19, 177147, 153786)
            assert j >= s+borde and (j > s+borde or k % modulo == resto)
        if i == s+2:
            primeras.add(k)
        minimos.setdefault(k, (s, f, j, a, i))
    print('h', h, 'huella', huella(archivo))
    print('filas', len(datos), 'índices', len(minimos), 'primera en s+2', len(primeras))
    print('índices por (j positivo, primera en s+2)',
          sorted(Counter((j > 0, k in primeras) for k, (_, _, j, _, _) in minimos.items()).items()))
    print('mínimos positivos por (rama, j−s−2)',
          sorted(Counter((f, j-s-2) for s, f, j, a, i in minimos.values() if j).items()))
    print('primera en s+2, j positivo, por (s, rama)',
          sorted(Counter((s, f) for k, (s, f, j, a, i) in minimos.items() if j and k in primeras).items()))
    return set(minimos)


def bordes():
    for f, base, periodo, l, paso_l, desfase in (
            (1, 849, 4374, 795, 4096, 11), (3, 153786, 177147, 113787, 131072, 17)):
        for s in range(int(f == 1), 101):
            modulo = 2**(s+2)
            v = (f*3**s) % 4
            divisor = gcd(81*periodo, modulo)
            resto = 2**s*v-81*base-21
            assert resto % divisor == 0
            t = (resto//divisor*pow(81*periodo//divisor, -1, modulo//divisor)) % (modulo//divisor)
            k, a = base+periodo*t, 81*(l+paso_l*t)+20
            assert rama(k) == (s, f) and a < 81*k+20
            y = orbita(81*k+20, s+2)
            visita = orbita(a, s+2+desfase)
            assert y[-1] == visita[-1] and y[-2] != visita[-2]
            if s <= 2:
                print('borde f s k A i j llegada', f, s, k, a, s+2, s+2+desfase, y[-1])
    print('bordes comprobados en ambas ramas hasta s=100')


def pendientes(simultanea, entrada, cruce):
    filas = [tuple(map(int, fila.split())) for fila in simultanea.read_text().splitlines()]
    derechos = {k for k, x, y, directa in filas if y and not x and not directa}
    assert len(derechos) == 107524 and not derechos.intersection(entrada)
    antes, plazos, despues = Counter(), Counter(), Counter()
    grupos = defaultdict(Counter)
    for k in derechos:
        s, f = rama(k)
        assert k % 32 != 19 and s+2 <= PLAZO
        borde, modulo, resto = (13, 4374, 849) if f == 1 else (19, 177147, 153786)
        posible = (s > 0 or f == 3) and (s+borde < PLAZO or
                   (s+borde == PLAZO and k % modulo == resto))
        grupos[f][posible] += 1
        for i, z in enumerate(orbita(81*k+20, PLAZO)):
            if z % 3 != 2 or 0 < i < s+2:
                continue
            antes[i] += 1
            if i != s+2 or posible:
                plazos[i] += 1
            if i != s+2:
                despues[i] += 1
    assert sum(antes.values()) == 1733490
    assert sum(antes.values())-sum(despues.values()) == len(derechos)
    print('a20', huella(simultanea))
    print('pendientes por rama y posibilidad por plazo', sorted((f, sorted(c.items())) for f, c in grupos.items()))
    print('consultas tras racha, tras umbrales, tras resolver s+2',
          sum(antes.values()), sum(plazos.values()), sum(despues.values()))
    with cruce.open('w', encoding='utf-8') as archivo:
        for i in range(PLAZO+1):
            fila = dict(serie='salida_racha', fecha='2026-12-16', indice=20,
                        plazo=i, total=len(derechos), formula=antes[i],
                        copa=plazos[i], ambas=plazos[i])
            print(json.dumps(fila, separators=(',', ':')), file=archivo)
    print('cruce', huella(cruce))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for argumento in ('salida20', 'salida21', 'simultanea', 'cruce'):
        parser.add_argument(argumento, type=Path)
    opciones = parser.parse_args()
    bordes()
    indices = franja(20, opciones.salida20)
    franja(21, opciones.salida21)
    pendientes(opciones.simultanea, indices, opciones.cruce)


if __name__ == '__main__':
    main()
