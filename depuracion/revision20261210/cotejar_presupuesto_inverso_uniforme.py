"""Certifica el coste de gastar trits para cada unidad y construye un visitante menor de 3 mod 24."""
import argparse
from fractions import Fraction
from itertools import count
from math import gcd

from cotejar_una_progresion_suficiente import paso


def valores(p, plazo):
    m = 3**p
    modulo = 3*m
    bases = [i for i in range(m) if i % 3]
    inversos = []
    y = 1
    for _ in range(2*m):
        inversos.append(y)
        y = (y if y % 2 == 0 else y+modulo)//2
    assert y == 1 and len(set(inversos)) == 2*m
    destinos = [((2*y-1)//3) % m if y % 3 == 2 and (2*y-1) % 9 else -1 for y in inversos]
    previos = [bytes(m)]
    normalizados = {bytes(len(bases)): (0, 0)}
    maximos = [0]
    for n in range(1, plazo+1):
        anterior = previos[-1]
        infinito = maximos[-1]+2*m+1
        directos = [anterior[z] if z >= 0 else infinito for z in destinos]
        # Una vuelta prepara la frontera circular; la segunda fija todas las distancias.
        siguiente = infinito
        for directo in directos:
            siguiente = min(directo, siguiente+1)
        distancias = [0]*modulo
        for y, directo in zip(inversos, directos):
            siguiente = min(directo, siguiente+1)
            distancias[y] = siguiente
        if n in (1, 71, 83):
            assert all(distancias[y] == min(d, 1+distancias[(2*y) % modulo])
                       for y, d in zip(inversos, directos))
        nuevo = bytearray(m)
        for u in bases:
            nuevo[u] = max(distancias[u], distancias[u+m], distancias[u+2*m])
        previos.append(bytes(nuevo))
        maximos.append(max(nuevo))
        minimo = min(nuevo[u] for u in bases)
        firma = bytes(nuevo[u]-minimo for u in bases)
        if firma in normalizados:
            inicio, desplazamiento = normalizados[firma]
            periodo, aumento = n-inicio, minimo-desplazamiento
            assert all(nuevo[u] == previos[inicio][u]+aumento for u in bases)
            exceso = max(periodo*v-aumento*k for k, v in enumerate(maximos))
            print(f'p={p}, unidades={len(bases)}, inicio={inicio}, período={periodo}, '
                  f'aumento={aumento}, exceso sobre la recta={exceso}/{periodo}.')
            return previos, inicio, periodo, aumento, exceso
        normalizados[firma] = n, minimo
    raise ValueError(f'Falta una repetición hasta el plazo {plazo}.')


def camino_inverso(y, grados, datos):
    niveles, inicio, periodo, _, _ = datos
    m = len(niveles[0])
    palabra = []
    for n in reversed(range(grados)):
        indice = n if n < inicio else inicio+(n-inicio) % periodo
        costes = niveles[indice]
        mejor = None
        for d in count():
            if mejor is not None and d > mejor[0]:
                break
            z, resto = divmod((y << (d+1))-1, 3)
            if resto or z % 3 == 0:
                continue
            candidato = d+costes[z % m], d, z
            if mejor is None or candidato < mejor:
                mejor = candidato
        _, d, y = mejor
        palabra.append('E'*d+'O')
    return y, ''.join(palabra)


def subclase(y, M, datos, adicionales=0):
    m = 3**M
    x = y % m
    z, palabra = camino_inverso(x, M, datos)
    e = palabra.count('E')
    assert 6*e <= 7*M+24 and z > 0
    periodo, salto = m, 1 << (M+e)
    cola = 'O'*(M+7+adicionales)+'EOO'
    for letra in cola:
        if letra == 'O':
            k = (2-z)*pow(salto, -1, 3) % 3
            x += k*periodo
            periodo *= 3
            z, resto = divmod(2*(z+k*salto)-1, 3)
            assert not resto
        else:
            z *= 2
        salto *= 2
    k = -z*pow(salto, -1, 3) % 3
    x += k*periodo
    z += k*salto
    periodo *= 3
    salto *= 3
    palabra += cola
    assert 0 < x < periodo == 3**(2*M+10+adicionales) and x % m == y % m
    assert len(palabra) <= (19*M)//6+14+adicionales and 0 < z < x and z % 24 == 3
    g = Fraction(salto, periodo)
    assert g**6 <= Fraction(2**14, 3**9)**6 * Fraction(2**19, 3**12)**M < 1
    for a, destino in ((z, x), (z+salto, x+periodo)):
        for letra in reversed(palabra):
            assert a % 2 == int(letra == 'O')
            a = paso(a)
        assert a == destino
    return x, periodo, z, salto, palabra, e


def comprobar_pareja(y, M, datos):
    _, _, _, _, palabra, e = subclase(y, M, datos)
    print(f'Resto {y} a M={M}: {e} pares hasta el trit libre, {len(palabra)} pasos '
          f'del visitante, clase confirmada módulo 3^{2*M+10}.')


def comprobar_progresion(resto, modulo, datos):
    x = resto or modulo
    paso_x = modulo
    if modulo % 3:
        if x % 3 == 0:
            x += modulo
        paso_x *= 3
    y, paso_y, j = x, paso_x, 0
    adicionales = 0
    if x % 3 == 0:
        # En x + paso_x*k se fija ahora la primera salida impar.
        while y % 2 == 0 and paso_y % 2 == 0:
            y //= 2
            paso_y //= 2
            j += 1
        if paso_y % 2:
            if y % 2 == 0:
                y += paso_y
                x += paso_x
            paso_x *= 2
            paso_y *= 2
        assert y % 2
        y = (3*y+1)//2
        paso_y = 3*paso_y//2
        j += 1
        adicionales = 2
    trits = 0
    u = paso_y
    while u % 3 == 0:
        trits += 1
        u //= 3
    base, periodo, a, salto, palabra, _ = subclase(y, trits, datos, adicionales)
    comun = gcd(paso_y, periodo)
    assert (base-y) % comun == 0
    indice = periodo//comun
    k = ((base-y)//comun * pow(paso_y//comun, -1, indice)) % indice
    x += k*paso_x
    y += k*paso_y
    a += (y-base)//periodo*salto
    nuevo_paso = indice*paso_x
    nuevo_salto = ((indice*paso_y)//periodo)*salto
    assert 0 < nuevo_salto < nuevo_paso and nuevo_salto % 24 == 0
    assert nuevo_paso % modulo == 0 and x % modulo == resto and j <= (modulo & -modulo).bit_length()
    for n in (0, 1, 17):
        inicio, destino = a+n*nuevo_salto, x+n*nuevo_paso
        assert 0 < inicio < destino and inicio % 24 == 3
        for _ in range(j):
            destino = paso(destino)
        for letra in reversed(palabra):
            assert inicio % 2 == int(letra == 'O')
            inicio = paso(inicio)
        assert inicio == destino
    return j, len(palabra)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--miradas', nargs='+', type=int, required=True)
    ap.add_argument('--plazo', type=int, required=True)
    ap.add_argument('--parejas', nargs='+', required=True, help='Pares resto,M.')
    ap.add_argument('--modulos-hasta', type=int, default=0)
    args = ap.parse_args()
    if not all(1 <= p <= 11 for p in args.miradas) or 11 not in args.miradas or args.plazo < 1:
        ap.error('Incluya la mirada 11 entre las miradas de 1 a 11 y un plazo positivo.')
    for p in args.miradas:
        resultado = valores(p, args.plazo)
        if p == 11:
            datos = resultado
    assert datos[1:] == (71, 12, 14, 48)
    for pareja in args.parejas:
        y, M = map(int, pareja.split(','))
        if y % 3 == 0 or M < 1:
            ap.error('Se requieren residuos coprimos con tres y M positivo.')
        comprobar_pareja(y, M, datos)
    if args.modulos_hasta:
        resultados = [comprobar_progresion(r, d, datos)
                      for d in range(1, args.modulos_hasta+1) for r in range(d)]
        print(f'{len(resultados)} progresiones, módulos 1 a {args.modulos_hasta}. '
              f'Máximos observados j={max(j for j, _ in resultados)}, '
              f'h={max(h for _, h in resultados)}.')
