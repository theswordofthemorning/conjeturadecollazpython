"""Calcula por iteración directa las clases y las estadísticas exactas de los cortes."""
import argparse


def etiqueta(x, k):
    impares = 0
    for _ in range(k):
        if x % 2:
            x = 3*x + 1
            impares += 1
        x //= 2
    return x, impares


def medidas(k):
    ancho = 1 << k
    extremos = {}
    for x in range(ancho):
        clave = etiqueta(x, k)
        if clave not in extremos:
            extremos[clave] = [x, x]
        else:
            extremos[clave][1] = x
    cambios = [0] * (ancho + 1)
    suma_longitudes = 0
    for primero, ultimo in extremos.values():
        cambios[primero+1] += 1
        cambios[ultimo+1] -= 1
        suma_longitudes += ultimo-primero
    nivel = maximo = primer_corte = suma = 0
    for r in range(ancho):
        nivel += cambios[r]
        suma += nivel
        if nivel > maximo:
            maximo = nivel
            primer_corte = r
    assert suma == suma_longitudes and nivel + cambios[ancho] == 0
    a = len(extremos)
    return a, a+maximo, primer_corte, suma


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--hasta', type=int, required=True)
    args = parser.parse_args()
    if args.hasta < 0:
        parser.error('El último índice debe ser no negativo.')
    for k in range(args.hasta+1):
        print(k, *medidas(k))
