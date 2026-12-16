"""Un mismo origen n. Primer cruce de pendiente en las inversas de n y 3n+2."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from pathlib import Path
from hashlib import sha256
import json

RESTOS = (0, 1, 3, 6, 7)


def ramas(k, e):
    # Se invierte por bloques de pares seguidos de una inversión impar.
    # Después de w impares, el valor es (2^j * 3^e * n + c)/3^w.
    def visita(j, w, c):
        u = w-e
        if u > 0 and 2**j < 3**u:
            assert c % 3**e == 0
            b = c//3**e
            r = (-b*pow(2**j, -1, 3**u)) % 3**u
            yield u, r, j, b, e
            return
        if u == k:
            return
        tope = (3**k).bit_length()-1-j-(k-u)
        for p in range(tope+1):
            d = 2**(p+1)*c-3**w
            if d % 3**e == 0:
                yield from visita(j+p+1, w+1, d)
    yield from visita(0, 0, 3**e-1)


def criba(k):
    datos = sorted(t for e in (0, 1) for t in ramas(k, e))
    tabla = {}
    for u, r, j, b, e in datos:
        assert b < 0
        if u < 2:
            assert all(a % 3**u != r for a in RESTOS)
            continue
        if r % 9 not in RESTOS:
            continue
        assert 2**j*r+b > 0 and (2**j*r+b) % 3**u == 0
        if not any((d, r % 3**d) in tabla for d in range(2, u+1)):
            tabla[u, r] = (j, b, e)
    return datos, tabla


def cola(tabla, k, inicio, fin):
    # Hasta inicio, excluir los prefijos que ya obligan a una clase resuelta.
    assert 2 <= inicio < fin and 2**inicio < 3**k
    estados = Counter()

    def abrir(j, u, c, e):
        if u > 0 and 2**j < 3**u:
            return
        if j == inicio:
            if u >= 2:
                r = (-(c//3**e)*pow(2**j, -1, 3**u)) % 3**u
                if r % 9 not in RESTOS:
                    return
                if any((d, r % 3**d) in tabla for d in range(2, u+1)):
                    return
            estados[u] += 1
            return
        abrir(j+1, u, 2*c, e)
        d = 2*c-3**(u+e)
        if d % 3**e == 0:
            abrir(j+1, u+1, d, e)

    for e in (0, 1):
        abrir(0, -e, 3**e-1, e)
    print('Vivos por exponente en el corte', inicio, sorted(estados.items()))
    hojas = Counter()
    for j in range(inicio+1, fin+1):
        otros = Counter()
        for u, t in estados.items():
            otros[u] += t
            if 2**j < 3**(u+1):
                if u+1 > k:
                    hojas[u+1] += t
            else:
                otros[u+1] += t
        estados = otros
    hasta = sum(Fraction(t, 3**u) for u, t in hojas.items())
    resto = sum(Fraction(t*3**(u+1), 3*4**fin) for u, t in estados.items())
    return hasta, resto


def firma(datos):
    return sha256(''.join('%d %d %d %d %d\n' % t for t in datos).encode()).hexdigest()


def ejecutar(ruta, k, inicio, fin):
    datos, tabla = criba(k)
    print('Palabras, huella', len(datos), firma(datos))
    print('Clases disjuntas, huella', len(tabla),
          firma([(u, r, *t) for (u, r), t in sorted(tabla.items())]))
    cuentas = Counter((u, r % 9, e) for (u, r), (_, _, e) in tabla.items())
    previos = {r: t-a for r, t, a, *_ in map(json.loads,
                (ruta/'por_resto_cuarto_20261215.jsonl').read_text().splitlines())}
    assert sum(previos.values()) == 34575106
    total = 6800*2**14
    patron = 3**(k-2)
    union = 0
    filas, cruces = [], []
    for u in range(2, k+1):
        por_resto = [cuentas[u, r, e] for r in RESTOS for e in (0, 1)]
        if not sum(por_resto):
            continue
        print('Exponente y clases nuevas por resto y destino', u, *por_resto)
        a = sum(v*cuentas[u, r, 0] for r, v in previos.items())*3**(k-u)
        b = sum(v*cuentas[u, r, 1] for r, v in previos.items())*3**(k-u)
        union += a+b
        filas.append([u, *por_resto, a, b, union])
        base = (total-sum(previos.values()))*patron
        cruces.append(dict(serie='dos_destinos', fecha='2026-12-15', indice=30, plazo=u,
                           total=total*patron, formula=base, copa=base+union, ambas=base))
    (ruta/'cruce_destinos_20261215.jsonl').write_text(''.join(
        json.dumps(fila, separators=(',', ':'))+'\n' for fila in cruces), encoding='utf8')
    (ruta/'ganancias_destinos_20261215.jsonl').write_text(''.join(
        json.dumps(fila, separators=(',', ':'))+'\n' for fila in filas), encoding='utf8')
    for r in RESTOS:
        x = sum(v*3**(k-u) for (u, a, e), v in cuentas.items() if a == r)
        print('Resto, cubiertas, posibles', r, x, patron)
    baja = sum(Fraction(1, 3**u) for u, r in tabla)*Fraction(9, 5)
    h, z = cola(tabla, k, inicio, fin)
    alta = baja+Fraction(9, 5)*(h+z)
    print('Fracción relativa a los cinco restos', baja, 'por millón abajo', int(10**6*baja))
    print('Colas por mil millones arriba', -(-10**9*h//1), -(-10**9*z//1))
    print('Por millón arriba', -(-10**6*alta//1))
    print('En el resto del paso 30', Fraction(union, patron*sum(previos.values())))
    ganada = Fraction(union, patron*total)
    global30 = Fraction(total-sum(previos.values()), total)+ganada
    print('Ganancia y unión sobre 6800', ganada, global30, int(10**8*global30))
    print('Cota superior relativa de la unión', -(-10**8*(global30+Fraction(9, total)*
          max(previos.values())*(h+z))//1))


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta', type=Path, required=True)
    for nombre in ('k', 'inicio', 'fin'):
        parser.add_argument('--'+nombre, type=int, required=True)
    ejecutar(**vars(parser.parse_args()))
