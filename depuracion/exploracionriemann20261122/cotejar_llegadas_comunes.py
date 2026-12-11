"""Llegadas con coeficiente menor que uno, por semillas y por partes impares."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd


def por_semillas(maximo, reloj):
    conteos = Counter()
    elegidas = set()
    for m in range(3, maximo+1):
        x, potencia = m, 1
        for t in range(1, reloj+1):
            impar = x % 2
            if impar:
                potencia *= 3
                x = (3*x+1)//2
            else:
                x //= 2
            if x == 1:
                break
            if x > m and potencia < 1 << t:
                conteos[t] += 1
                if impar and potencia > 1 << (t-1):
                    elegidas.add((x, m, t))
    return conteos, elegidas


def por_impares(maximo, reloj):
    resultados = {}
    for o in range(1, maximo+1, 2):
        x, largo, potencia = o, 0, 1
        camino = []
        while x > 1 and largo < reloj:
            camino.append(x)
            y = (3*x+1)//2
            largo += 1
            potencia *= 3
            b = potencia.bit_length()
            if b > reloj:
                break
            if b >= largo:
                m = o << (b-largo)
                if 3 <= m <= maximo and m < y:
                    resultados[y, m, b] = tuple(camino)
            ceros = (y & -y).bit_length()-1
            largo += ceros
            x = y >> ceros
    return resultados


def cotejar(maximo, reloj):
    conteos, semillas = por_semillas(maximo, reloj)
    rutas = por_impares(maximo, reloj)
    assert semillas == rutas.keys()
    grupos = defaultdict(dict)
    for (y, m, t), ruta in rutas.items():
        assert ruta[0] not in grupos[y]
        grupos[y][ruta[0]] = (m, t, ruta)
    formas = {}
    divisores = 0
    for y, datos in grupos.items():
        cercanos = [(o, m) for o, (m, _, _) in sorted(datos.items()) if 16*y < 19*m]
        for (o, m), (v, n) in combinations(cercanos, 2):
            escala = gcd(m & -m, n & -n)
            forma = (m//escala, n//escala)
            assert formas.setdefault((o, v), forma) == forma
            if y % 2 and escala >= 2:
                g = gcd(y-m, y-n)
                assert g % 2 and abs(forma[0]-forma[1]) % g == 0
                divisores += 1
    print('Pares de impares con escala relativa única', len(formas),
          'comprobaciones del divisor en extremo impar', divisores)
    record = []
    for y, datos in grupos.items():
        for m, t, ruta in datos.values():
            cadena = [(o, *datos[o][:2]) for o in ruta if o in datos]
            if len(cadena) > len(record):
                record, extremo = cadena, y
    print('Todas las subidas estrictas con coeficiente menor que uno:', sorted(conteos.items()))
    print('Total', sum(conteos.values()), 'llegadas elegidas', len(semillas), 'extremos', len(grupos))
    if record:
        print('Mayor grupo entre todas las ramas (cantidad, extremo):',
              max((len(datos), y) for y, datos in grupos.items()))
        print('Sobre una sola órbita:', len(record), 'en', extremo,
              '(impar de la órbita, semilla, reloj)', record)
    return conteos, record


def cotas_por_ventana(longitudes):
    # Los puntos 2^{ {j log₂3} } se ordenan exactamente sin logaritmos.
    # Una ventana de H índices tiene una fase inicial arbitraria.
    for h in longitudes:
        puntos = sorted(Fraction(p, 1 << (p.bit_length()-1)) for p in
                        (3**i for i in range(h)))
        circulo = puntos + [2*x for x in puntos]
        derecho = mayor = 0
        for izquierdo in range(h):
            while derecho < izquierdo+h and 16*circulo[derecho] < 19*circulo[izquierdo]:
                derecho += 1
            mayor = max(mayor, derecho-izquierdo)
        print('Bloque de', h, 'impares: a lo sumo', mayor, 'orígenes simultáneos')


def exponente_fase(h):
    """Dos elevado a la parte fraccionaria de −h·log₂3, incluso para h negativo."""
    p = 3**abs(h)
    if h > 0:
        return Fraction(1 << p.bit_length(), p)
    return Fraction(p, 1 << (p.bit_length()-1))


def exponente_necesario(racional):
    # Menor entero e ≥ 0 con el racional positivo a lo sumo 2^e.
    return ((racional.numerator-1)//racional.denominator).bit_length()


def cotejar_media(origenes):
    plazos = [(2, 3), (5, 8), (12, 19), (41, 65), (53, 84)]
    for q, p in plazos:
        assert (1 << (q*p-1)) < 3**(q*q) < (1 << (q*p+1))
        puntos = sorted(exponente_fase(h) for h in range(q))
        for a, b in zip(puntos, puntos[1:]+[2*puntos[0]]):
            assert (b/a)**(2*q) > 2
    filas = bloques = ordinarios = 0
    for semilla in origenes:
        o, y, reloj, origen = [], [], [], []
        x, t = semilla, 0
        vistos = set()
        while x not in vistos and len(y) < plazos[-1][0]:
            vistos.add(x)
            if x % 2:
                o.append(x)
                origen.append(t)
                x = (3*x+1)//2
                y.append(x)
                reloj.append(t+1)
            else:
                x //= 2
            t += 1
        for q in (2, 5, 8, 12, 17, 29, 41, 46, 53):
            if len(y) < q:
                continue
            d = max(d for d, _ in plazos if d <= q)
            n_bloques = q//d
            assert len(set(y[:q])) == q
            corrector = Fraction(1)
            for x in o[:q]:
                corrector *= 1 + Fraction(1, 3*x)
            assert corrector < 2
            llegadas = 0
            for destino in range(1, q+1):
                for r in range(destino):
                    h = destino-r
                    k = (3**h).bit_length() - reloj[destino-1] + origen[r]
                    if k >= 0 and (o[r] << k) < y[destino-1]:
                        llegadas += 1
            # Se varía la parte retenida de la suma y se comprueban también sus arcos,
            # antes de descontar las fechas iniciales y los destinos bajos.
            for limite in range(1, min(10, q)+1):
                ancho = ponderado = Fraction(1)
                for r in reversed(range(limite)):
                    ancho *= 1 + Fraction(1, 3*o[r])
                    ponderado *= ancho
                    cuenta = sum(1 < exponente_fase(j-r) < ancho for j in range(1, q+1))
                    assert exponente_necesario(ancho**(n_bloques*d)) <= cuenta + 3*n_bloques
                    filas += 1
                coste = limite*(limite-1+3*n_bloques)+sum(o[:limite])
                assert exponente_necesario(ponderado**(n_bloques*d)) <= llegadas+coste
                if q != d:
                    ordinarios += 1
                bloques += 1
    print('Cotas finitas de la media', bloques, 'arcos individuales', filas,
          'plazos fuera de los convergentes', ordinarios, 'separación exacta en cinco denominadores')


if __name__ == '__main__':
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument('--maximo', type=int, required=True)
    opciones.add_argument('--reloj', type=int, required=True)
    opciones.add_argument('--medias', type=int, nargs='+', required=True)
    opciones.add_argument('--bloques', type=int, nargs='+', required=True)
    args = opciones.parse_args()
    if min(args.maximo, args.reloj, *args.bloques, *args.medias) <= 0:
        opciones.error('Se requieren límites positivos.')
    cotejar(args.maximo, args.reloj)
    cotas_por_ventana(args.bloques)
    cotejar_media(args.medias)
