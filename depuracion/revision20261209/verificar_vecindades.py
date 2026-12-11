"""Reproduce las fronteras aisladas y los certificados vecinos de Cerdá."""

from argparse import ArgumentParser
from collections import Counter
from itertools import groupby, product

from contar_salidas import hijos, por_estados, por_residuos
from verificar_longitudes import cargas_hasta


def aislamientos(etiquetas, distancias):
    piezas = [sum(1 for _ in grupo) for _, grupo in groupby(etiquetas)]
    menores = Counter(min(a, b) for a, b in zip(piezas, piezas[1:]))
    filas = []
    for d in distancias:
        separadas = sum(n for largo, n in menores.items() if largo >= d)
        discordantes = sum(x != y for x, y in zip(etiquetas, etiquetas[d:]))
        assert d*separadas <= discordantes
        filas.append((d, separadas, discordantes))
    return filas


def firma(n, pasos):
    """Iterado, impares y término de la palabra afín, sin detenerse al llegar a uno."""
    x, impares, termino = n, 0, 0
    for j in range(pasos):
        if x % 2:
            x = (3*x+1)//2
            impares += 1
            termino = 3*termino+2**j
        else:
            x //= 2
    assert 2**pasos*x == 3**impares*n+termino
    return x, impares, termino


def deficit_por_certificados(a, pasos):
    r = 1 if a % 4 == 0 else 2
    q = 3**(r+1)*(a+1)
    modulo = 2**pasos
    # H parte del valor auténtico y luego se reduce por periodicidad de la palabra.
    h = ((q-1)//4) % modulo
    visitados = set()
    malos = 0
    for _ in range(modulo//2):
        assert h not in visitados
        visitados.add(h)
        y, u, b = firma(h, pasos)
        z, v, c = firma(9*h+2, pasos)
        # Tras cancelar 2t en K y sustituir el término de cada certificado.
        igual = u == v+2 and 4*b-3**u == 4*c-3**v
        assert igual == (u == v+2 and y == z)
        malos += not igual
        h = (9*h+2) % modulo
    return malos


def comprobar_terminales(a, pasos):
    r = 1 if a % 4 == 0 else 2
    grupos = []
    for j in range(28):
        primero = 3**(r+2*j)*(a+1)-1
        segundo = 3*primero+2
        h = segundo//4
        assert firma(primero, 2)[0] == firma(segundo, 2)[0] == h
        valor, u, b = firma(h, pasos)
        assert firma(primero, pasos+2)[0] == firma(segundo, pasos+2)[0] == valor
        grupos.append(((2*j+u, 4*b-3**u), valor))
    for _, grupo in groupby(grupos, key=lambda par: par[0]):
        assert len({valor for _, valor in grupo}) == 1


def deficit_por_cadena(signo, pasos):
    estados = Counter({(2, signo): 1})
    for _ in range(pasos-1):
        siguientes = Counter()
        for estado, peso in estados.items():
            for hijo in hijos(*estado):
                siguientes[hijo] += peso
        estados = siguientes
    return 2**(pasos-1)-estados[0, 0]


def principal():
    argumentos = ArgumentParser(description=__doc__)
    argumentos.add_argument('--bits', type=int, required=True)
    argumentos.add_argument('--profundidad', type=int, required=True)
    opciones = argumentos.parse_args()
    if not 4 <= opciones.bits <= 23 or not 2 <= opciones.profundidad <= 20:
        argumentos.error('Use bits entre 4 y 23 y profundidad entre 2 y 20.')
    for largo in range(1, 9):
        for palabra in product((0, 1, None), repeat=largo):
            aislamientos(palabra, range(1, largo+2))
    y = 2**opciones.bits
    etiquetas = cargas_hasta(2*y)[y:2*y]
    ds = [d for d in (1, 2, 4, 8, 16, 32, 64, 128) if d < y]
    print('distancia,fronteras_con_ambos_lados_largos,pares_discordantes')
    for fila in aislamientos(etiquetas, ds):
        print(*fila, sep=',')
    salidas, fusiones = por_residuos(14)
    assert (salidas, fusiones) == por_estados(14)
    assert 2**14-fusiones == 10254
    print('N,clases_por_paridad,fallos_H_par,fallos_H_impar')
    for n in range(2, opciones.profundidad+1):
        esperados = [deficit_por_cadena(s, n) for s in (1, -1)]
        for a in (0, 4, 6, 10, 12, 16):
            h0 = (3**(2 if a % 4 == 0 else 3)*(a+1)-1)//4
            assert h0 % 2 == (a//4) % 2
            assert deficit_por_certificados(a, n) == esperados[h0 % 2]
            comprobar_terminales(a, n)
        print(n, 2**(n-1), *esperados, sep=',')


if __name__ == '__main__':
    principal()
