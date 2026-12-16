"""Enumerar hacia delante desde m, comprobando sufijos y la cola por conservación."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json


def atajo(x):
    return (3*x+1)//2 if x % 2 else x//2


def verificar_serie(k):
    for e in (0, 1):
        for u in range(1, k+1):
            j = (3**u).bit_length()-1
            if 3**(u-1) > 2**(j-1):
                continue

            def paso(t, w, a):
                if w > u+e or j-t < u+e-w:
                    return
                if t and 2**(j-t)*3**w < 3**u:
                    return
                if t == j:
                    z = (3**e-1)*2**j-a
                    if z % 3**e:
                        return
                    b = z//3**e
                    r = -(pow(2, -j, 3**u)*b) % 3**u
                    m, resto = divmod(2**j*r+b, 3**u)
                    assert not resto and 0 < m < r and 2**j < 3**u
                    x = m
                    cuenta = 0
                    for _ in range(j):
                        cuenta += x % 2
                        x = atajo(x)
                    assert cuenta == u+e and x == 3**e*(r+1)-1
                    yield u, r, j, b, e
                    return
                yield from paso(t+1, w+1, 3*a+2**t)
                yield from paso(t+1, w, a)
            yield from paso(0, 0, 0)


def huella(filas):
    texto = ''.join(' '.join(map(str, v))+'\n' for v in filas)
    return sha256(texto.encode()).hexdigest()


def frontera(tabla, k, inicio, fin):
    # Leer hacia delante todas las paridades a partir de su representante binario.
    assert 2**inicio < 3**k
    vivas = Counter()
    for m in range(2**inicio):
        y, v = m, 0
        for _ in range(inicio):
            v += y % 2
            y = atajo(y)
        # Para todo sufijo, 3^(impares del sufijo) <= 2^(longitud)*3^e.
        for e in [0, 1]:
            if v >= e:
                u = v-e
                if y % 3**e != 3**e-1:
                    continue
                r = (y//3**e) % 3**u
                if (u >= 2 and r % 9 in (2, 4, 5, 8)) or any(
                        (i, r % 3**i) in tabla for i in range(2, u+1)):
                    continue
            else:
                u = -1
            x = m
            paso = 1
            legal = True
            for i in range(inicio):
                if 3**max(u, 0) > paso*2**(inicio-i):
                    legal = False
                    break
                paso *= 3 if x % 2 else 1
                x = atajo(x)
            if legal:
                vivas[u] += 1
    print('Prefijos vivos', sorted(vivas.items()))
    cota = sum(F(v*3**(u+1), 3*4**inicio) for u, v in vivas.items())
    for j in range(inicio+1, fin+1):
        w = max(vivas)+1
        sg = Counter({u: vivas[u]+vivas[u-1] for u in range(-1, w+1)})
        if 3**w > 2**j:
            v = sg.pop(w)
            cota -= F(v*3**w, 4**j)
            if w > k:
                cota += F(v, 3**w)
        vivas = sg
    return cota


def ejecutar(ruta, k, inicio, fin):
    datos = sorted(verificar_serie(k))
    print('Palabras', len(datos), huella(datos))
    tabla = {}
    for u, r, j, b, e in datos:
        if u < 2 or r % 9 not in (0, 1, 3, 6, 7):
            continue
        if not any((d, r % 3**d) in tabla for d in range(2, u+1)):
            tabla[u, r] = (j, b, e)
    print('Clases', len(tabla), huella([(u, r, *v) for (u, r), v in sorted(tabla.items())]))
    esperadas = (ruta/'evidencia_destinos.txt').read_text()
    assert huella(datos) in esperadas and huella([(u, r, *v) for (u, r), v in sorted(tabla.items())]) in esperadas
    cota = frontera(tabla, k, inicio, fin)
    resto = {r: z+u+d for r, _, _, z, u, d in map(json.loads,
             (ruta/'por_resto_cuarto_20261215.jsonl').read_text().splitlines())}
    falta = sum(F(resto[r % 9], 3**(u-2)) for u, r in tabla)
    proporcion = sum(F(9, 5*3**u) for u, r in tabla)
    conjunto = 1-(sum(resto.values())-falta)/(6800*2**14)
    print('Densidad y límite superior por millón', proporcion, -(-10**6*(proporcion+F(9, 5)*cota)//1))
    union = conjunto+9*cota*max(resto.values())/(6800*2**14)
    print('Unión y límite superior por cien millones', conjunto, -(-10**8*union//1))
    assert str(conjunto) in esperadas and str(-(-10**8*union//1)) in esperadas


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta', type=Path, required=True)
    for nombre in ('k', 'inicio', 'fin'):
        parser.add_argument('--'+nombre, type=int, required=True)
    ejecutar(**vars(parser.parse_args()))
