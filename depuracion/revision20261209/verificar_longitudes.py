"""Longitudes y paridad de piezas en octavas completas y en ventanas recortadas."""

from argparse import ArgumentParser
from array import array
from collections import Counter
from fractions import Fraction
from itertools import groupby
from math import ceil, isqrt

from verificar_ventanas import contadores_directos


def cargas_hasta(limite):
    cargas = array("h", [0])*limite
    for n in range(2, limite):
        x, cambio = n, 0
        for _ in range(2000):
            if x % 2:
                x = (3*x+1)//2
                cambio -= 1
            else:
                x //= 2
                cambio += 1
            if x < n:
                break
        assert 0 < x < n
        cargas[n] = cambio+cargas[x]
    return cargas


def medir(etiquetas, inicio):
    """None representa un sitio fuera de la cuenca, sin asignarle carga."""
    ocupacion, longitudes, orientacion = Counter(), Counter(), Counter()
    x = inicio
    for q, grupo in groupby(etiquetas):
        longitud = sum(1 for _ in grupo)
        if q is not None:
            ocupacion[q] += longitud
            longitudes[q, longitud] += 1
            if longitud % 2:
                orientacion[q, x % 2] += 1
        x += longitud
    return ocupacion, longitudes, orientacion


def cuantiles(histograma):
    piezas = sum(histograma.values())
    masa = sum(l*n for l, n in histograma.items())
    if piezas == 0:
        return ()
    mediana_pieza = mediana_semilla = None
    acumulado = peso = 0
    for l, n in sorted(histograma.items()):
        acumulado += n
        peso += l*n
        if mediana_pieza is None and 2*acumulado >= piezas:
            mediana_pieza = l
        if mediana_semilla is None and 2*peso >= masa:
            mediana_semilla = l
    media_semilla = Fraction(sum(l*l*n for l, n in histograma.items()), masa)
    return masa, piezas, Fraction(masa, piezas), media_semilla, mediana_pieza, mediana_semilla


def distribucion(longitudes, carga=None):
    histograma = Counter()
    for (q, l), cuenta in longitudes.items():
        if carga is None or q == carga:
            histograma[l] += cuenta
    return histograma


def comprobar_intervalo(etiquetas, inicio):
    ocupacion, longitudes, orientacion = medir(etiquetas, inicio)
    pares = Counter(q for x, q in enumerate(etiquetas, inicio) if x % 2 == 0 and q is not None)
    for q, n in ocupacion.items():
        assert n-2*pares[q] == orientacion[q, 1]-orientacion[q, 0]
        histograma = distribucion(longitudes, q)
        assert sum(l*c for l,c in histograma.items()) == n
        assert sum(c for l,c in histograma.items() if l % 2) == orientacion[q, 1]+orientacion[q, 0]
    return ocupacion, longitudes, orientacion


def comprobar_rotacion(y, cargas):
    inicio = range(y, 2*y)
    ramas = (
        ([n for n in inicio if 3*n+1 < 4*y],
         [n for n in inicio if 2*n >= 3*y+1], 2, 1, 2, 1),
        ([n for n in inicio if 3*n+1 >= 4*y],
         [n for n in inicio if 4*n < 6*y+1], 4, 1, 1, 0),
    )
    destinos = []
    for fuente, destino, s, rs, rt, delta in ramas:
        muestra = [x for x in fuente if x % s == rs]
        imagenes = [(3*x+1)//s for x in muestra]
        assert imagenes == [z for z in destino if z % 3 == rt]
        assert all(cargas[z] == cargas[x]+delta for x,z in zip(muestra, imagenes))
        destinos.extend(destino)
    assert sorted(destinos) == list(inicio)
    for q in range(-4, 5):
        piezas = sum(1 for valor, _ in groupby(cargas[n] <= q for n in inicio) if valor)
        muestra_q = Fraction()
        diferencia = Fraction()
        for fuente, destino, s, rs, rt, delta in ramas:
            for x in fuente:
                if x % s == rs:
                    z = (3*x+1)//s
                    if cargas[x] <= q:
                        diferencia += Fraction(s,x)
                    if cargas[z] <= q:
                        diferencia -= Fraction(3,z)
                    if delta and cargas[x] == q:
                        muestra_q += Fraction(2,x)
        assert 0 <= muestra_q <= diferencia <= Fraction(5*(piezas+1), y)


def saltos_octava(y, cargas, b):
    previo = cargas[y]
    cambios = Counter()
    frontera = variacion = saltos_truncados = 0
    m = isqrt(b)
    recortado = max(-m,min(m+1, previo))
    for n in range(y+1,2*y):
        q = cargas[n]
        if q != previo:
            menor, mayor = sorted((q, previo))
            cambios[menor] += 1
            cambios[mayor] -= 1
            frontera += 1
            otro = max(-m,min(m+1,q))
            variacion += abs(otro-recortado)
            saltos_truncados += otro != recortado
            recortado = otro
            previo = q
    fuente = Counter(cargas[x] for x in range(y | 1,2*y,2) if 3*x+1 < 4*y)
    suma_cortes = cortes = corte_cero = 0
    for q in range(min(min(cambios, default=0), min(fuente, default=0), -m), max(max(cambios, default=0), max(fuente, default=0), m)+1):
        cortes += cambios[q]
        bordes = int(cargas[y] <= q)+int(cargas[2*y-1] <= q)
        piezas, resto = divmod(cortes+bordes, 2)
        assert resto == 0 and 3*fuente[q] <= 10*(piezas+1)
        if q == 0:
            corte_cero = cortes
        if -m <= q <= m:
            suma_cortes += cortes
    assert suma_cortes == variacion and cortes == 0
    assert variacion <= (2*m+1)*saltos_truncados <= (2*m+1)*frontera
    return frontera, corte_cero, variacion, saltos_truncados


def comprobar_estrecha():
    superior = Fraction(3**12, 2**19)
    inferior = Fraction(3**17, 2**27)
    assert inferior < 1 < superior and superior/inferior == Fraction(256,243) < Fraction(1065,1000)
    y = 1 << 46
    for o, e, izq, der in ((12, 19, y, y/inferior), (17, 27, y/inferior, y*superior/inferior)):
        modulo = 1 << e
        residuo = ((1 << o)*pow(3**o, -1, 1 << (e-o))-1) % modulo
        primera = residuo+modulo*ceil(Fraction(izq-residuo, modulo))
        for x in (primera, primera+modulo, primera+2*modulo):
            assert izq <= x < der
            z, cuenta = x, 0
            for paso in range(e):
                assert z > 1 and bool(z % 2) == (paso < o)
                if z % 2:
                    z = 3*z+1
                    cuenta += 1
                z //= 2
            assert cuenta == o and z*modulo == 3**o*x+3**o-2**o
            ex, ox = contadores_directos(x)
            ez, oz = contadores_directos(z)
            assert (ez-2*oz)-(ex-2*ox) == 2*o-e > 0


def verificar(bits):
    for inicio in (6, 7):
        for etiquetas in ([], [None], [0], [2,2,None,2,2,2], [0,1,0,None,None,0], [3]*8, [3]*9):
            comprobar_intervalo(etiquetas, inicio)
    cargas = cargas_hasta(1 << (bits+1))
    for y in range(4, min(68, len(cargas)//2+1)):
        comprobar_rotacion(y, cargas)
    comprobar_estrecha()
    previo = Counter({0:1})
    saltos = []
    print("b,semillas,piezas,piezas_impares,mediana_por_pieza,mediana_por_semilla")
    for b in range(1, bits+1):
        inicio = 1 << b
        ocupacion, longitudes, orientacion = comprobar_intervalo(cargas[inicio:2*inicio], inicio)
        for q in set(ocupacion) | {p+1 for p in previo}:
            assert ocupacion[q]-2*previo[q-1] == orientacion[q, 1]-orientacion[q, 0]
        previo = ocupacion
        n, piezas, media, otra_media, por_pieza, por_semilla = cuantiles(distribucion(longitudes))
        assert otra_media >= media and por_semilla >= por_pieza
        if b in (8, 12, 16, 18, 20, bits):
            print(b, n, piezas, sum(orientacion.values()), por_pieza, por_semilla, sep=",")
            saltos.append((b,*saltos_octava(inicio, cargas, b)))
    print("b,fronteras,cambios_umbral_cero,variacion_recortada,saltos_recortados")
    for fila in saltos:
        print(*fila,sep=",")
    if bits >= 18:
        inicio, fin = 262144, 279184
        _, longitudes, _ = comprobar_intervalo(cargas[inicio:fin], inicio)
        histograma = distribucion(longitudes, -12)
        independientes = []
        for x in range(inicio, fin):
            e, o = contadores_directos(x)
            independientes.append(e-2*o == -12)
        control = Counter(sum(1 for _ in grupo) for coincide, grupo in groupby(independientes) if coincide)
        inferiores = [q <= -12 for q in cargas[inicio:fin]]
        subpiezas = Counter()
        for lado, grupo in groupby(inferiores):
            subpiezas[lado] += 1
        assert abs(subpiezas[True]-subpiezas[False]) <= 1
        print(f"Umbral −12 en la misma ventana: {sum(inferiores)} semillas y "
              f"{subpiezas[True]} tramos por debajo o en el umbral, "
              f"{len(inferiores)-sum(inferiores)} y {subpiezas[False]} por encima.")
        assert control == histograma
        n, piezas, media, otra_media, mediana, mediana_semilla = cuantiles(histograma)
        assert (n, piezas, max(histograma)) == (1035, 499, 14)
        print(f"Carga −12 en [{inicio},{fin}): {dict(sorted(histograma.items()))}")
        print(f"Medias por pieza y por semilla: {media}, {otra_media}. "
              f"Medianas inferiores: {mediana}, {mediana_semilla}.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, choices=range(3, 24), default=20)
    verificar(parser.parse_args().bits)
