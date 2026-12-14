"""Enumerar todas las particiones y entradas posibles con programación dinámica."""
from argparse import ArgumentParser
from fractions import Fraction


ALFA_INF = Fraction(15849, 10000)
ALFA_SUP = Fraction(158497, 100000)


def paso(x):
    return (3*x+1)//2 if x%2 else x//2


def ciclos():
    fases = {}
    for inicio in (-1, -5, -17):
        z = inicio
        lista = []
        while z not in lista:
            lista.append(z)
            z = paso(z)
        assert z == inicio
        tasa = Fraction(sum(x%2 for x in lista), len(lista))*ALFA_INF
        for x in lista:
            assert x not in fases
            fases[x] = tasa
    assert len(fases) == 15 and min(fases) == -136
    return fases


def cubrir(x, longitud, fases):
    valores = [x]
    for _ in range(longitud):
        valores.append(paso(valores[-1]))
    maneras = [1]+[0]*longitud
    minimos = [0]+[longitud+1]*longitud
    productos = [Fraction(1)]+[None]*longitud
    tramos = 0
    for i in range(longitud):
        for origen, tasa in fases.items():
            z = origen
            peso = 0
            for j in range(i+1, longitud+1):
                if (valores[j-1]-z)%2:
                    break
                peso += z%2
                z = paso(z)
                l = j-i
                assert (valores[i]-origen) % (1 << l) == 0
                assert (valores[i]-origen)*3**peso == (valores[j]-z) << l
                if origen != -1:
                    assert 3*peso <= 2*l+5
                if origen < -10:
                    assert 11*peso <= 7*l+21
                maneras[j] += maneras[i]
                minimos[j] = min(minimos[j], minimos[i]+1)
                valor = productos[i]*tasa
                if productos[j] is None or valor < productos[j]:
                    productos[j] = valor
                tramos += 1
    # Mínimo de tramos y mínimo de producto pueden venir de guiones distintos.
    # Usar límites inferiores permite cotejar todas las elecciones a la vez.
    bits = (x+136).bit_length()-1
    razon = 2*ALFA_INF**2/3
    for j in range(longitud+1):
        assert maneras[j] > 0
        assert j <= (7*razon**(minimos[j]//2)-6)*(bits+14)
        assert j <= 120*(productos[j]-1)*(bits+600)
    return maneras[-1], minimos[-1], tramos


def contrastar(longitud):
    assert 2**15849 < 3**10000 and 3**100000 < 2**158497
    fases = ciclos()
    assert cubrir(1, 0, fases) == (1, 0, 0)
    assert cubrir(27, 70, fases)[1] == 17
    guiones = tramos = 0
    for x in range(1, 2**longitud+1):
        cantidad, _, total = cubrir(x, longitud, fases)
        guiones += cantidad
        tramos += total
    assert guiones == 15*16**(longitud-1)
    print('Fases |', len(fases), '| control vacío y 27 en 70 pasos comprobados')
    print('Longitud |', longitud, '| orígenes |', 2**longitud, '| guiones |', guiones, '| tramos válidos |', tramos)
    for k in (32, 63, 100, 256):
        for z in fases:
            x = 2**k+z
            assert cubrir(x, k, fases)[1] == 1
    print('Copias exactas de las quince fases a 32, 63, 100 y 256 pasos | 60')
    for familia, tasa, constante in [('Todas', 2*ALFA_SUP**2/3, 1015),
                                     ('Sin −1', 2*ALFA_SUP/3, 1601),
                                     ('Sólo −17', 7*ALFA_SUP/11, 1601)]:
        m = 0
        precio = 0
        while precio < 10**6:
            anterior = precio
            m += 1
            if familia == 'Todas':
                precio = (7*tasa**(m//2)-6)*constante
            else:
                precio = 120*(tasa**m-1)*constante
        print(f'{familia} | mínimo exigido {m} | techo entero con {m-1} tramos {int(anterior)}')


if __name__ == '__main__':
    argumentos = ArgumentParser(description=__doc__)
    argumentos.add_argument('--longitud', type=int, required=True, choices=range(1, 17))
    contrastar(argumentos.parse_args().longitud)
