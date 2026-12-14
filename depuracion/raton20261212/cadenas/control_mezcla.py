"""Control de las quince fases y de los cortes de una mezcla construida."""
from argparse import ArgumentParser
from collections import Counter

from control_dobles import construir, orbita
from control_intervalos import cubrir


def fases():
    salida = {}
    for inicio in [-1, -5, -17]:
        g = inicio
        while g not in salida:
            fila, pesos = orbita(g, 34)
            assert fila[33] == g
            assert pesos[33] >= 21
            salida[g] = [u % 2 for u in fila[:34]]
            g = fila[1]
        assert g == inicio
    assert len(salida) == 15
    return salida


def estudiar(valores, patrones, cuenta, marcas=None):
    n = len(valores)-34
    assert n >= 1
    bits = [z % 2 for z in valores]
    incompatibles = malos = 0
    for t in range(n):
        copia = tuple(bits[t:t+34]) in patrones
        malo = bits[t] != bits[t+33] or valores[t] == valores[t+33]
        if copia:
            assert not malo and valores[t+33] > valores[t]
            cuenta['copias'] += 1
        elif marcas is not None:
            assert any(t <= u <= t+33 for u in marcas)
        cuenta['malos'] += int(malo)
        cuenta['incompatibles'] += int(not copia)
        cuenta['ventanas'] += 1
        malos |= int(malo) << t
        incompatibles |= int(not copia) << t
    if marcas is not None:
        # Los cortes son sitios marcados de ancho uno.
        assert len(cubrir(malos, 34)) <= len(cubrir(incompatibles, 34)) <= len(marcas)
    return len(cubrir(incompatibles, 34))


def ejecutar(tope, pasos):
    if not __debug__ or tope < 27 or pasos < 70:
        raise ValueError('Activar comprobaciones, usar tope >= 27 y pasos >= 70')
    palabras = fases()
    patrones = {tuple(v) for v in palabras.values()}
    assert len(patrones) == 15
    cuenta = Counter()
    for x in range(1, tope+1):
        estudiar(orbita(x, pasos)[0], patrones, cuenta)
    for g in palabras:
        estudiar(orbita((1 << pasos)+g, pasos)[0], patrones, cuenta, [])
        for h in palabras:
            for corte in [1, 33, 34, pasos//2, pasos-34, pasos-1]:
                a = [v % 2 for v in orbita(g, corte)[0][:-1]]
                b = [v % 2 for v in orbita(h, pasos-corte)[0][:-1]]
                estudiar(construir(a+b)[0], patrones, cuenta, [corte])
                cuenta['mezclas'] += 1
    print('Orígenes 1 a', tope, 'y', len(palabras), 'copias puras de', pasos, 'entradas')
    print('Pesos por cada 33 entradas', sorted(sum(v[:33]) for v in palabras.values()))
    for clave, valor in sorted(cuenta.items()):
        print(clave, valor)
    ejemplo = estudiar(orbita(27, 70)[0], patrones, Counter())
    print('Mínimo de sitios que tocan cada ventana incompatible para 27 en 70 entradas', ejemplo)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--tope', type=int, required=True)
    parser.add_argument('--pasos', type=int, required=True)
    opciones = parser.parse_args()
    ejecutar(opciones.tope, opciones.pasos)
