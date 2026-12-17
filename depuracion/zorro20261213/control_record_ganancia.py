"""Comparar récords por paridades, por visitas a 20 módulo 27 y por precios de flechas."""
import argparse
from collections import Counter

from control_cierre_techo import fuente, valor
from control_emparejar_fuente import grafo, separar
from control_regreso_total import exigir, paso


def visitas(m, M, plazo):
    mayor = m
    registros = []
    x = m
    for j in range(plazo+1):
        if j >= 2 and x % 27 == 20:
            n = x//27
            c = 24*n+17
            if c > M:
                return registros, n
            if c > mayor:
                registros.append(n)
                mayor = c
        x = paso(x)
    raise ValueError(("No se encontró la marca dentro del plazo elegido", m, M, plazo))


def exitos(m, h, S):
    x = m
    dos = tres = 1
    previos = []
    fechas = []
    baja = False
    for i in range(h+1):
        if all(tres*b > a*dos for a, b, _ in previos):
            exigir(all(x > y for _, _, y in previos), (i, m, x))
            if i >= 2 and x % 4 == 2:
                exigir(x % 36 == 26, (m, i, x))
                if 3*dos <= tres and tres*2*2**h < S*dos:
                    fechas.append(x//36)
        previos.append((tres, dos, x))
        baja |= x < m
        if x % 2:
            tres *= 3
        dos *= 2
        x = paso(x)
    return fechas, baja


def revisar(h, M, plazo):
    pares, entradas, cierres, _ = grafo((M-17)//24, -1)
    exigir(not cierres, ("Cierre en el intervalo", cierres[:1]))
    abiertos, _ = separar(pares, entradas)
    cadenas = {camino[0]: camino for camino in abiertos if camino[0] < 2**h}
    adicionales = set()
    conteos = Counter()
    minimos = registros = caidas = con_caida = 0
    for m in range(2, 2**h):
        if m % 12 not in (3, 7) or valor(m) % 4 != 3 or m in entradas:
            continue
        minimos += 1
        camino = cadenas.get(m, [m])
        marcas, ultima = visitas(m, M, plazo)
        exigir(fuente(ultima) == camino[-1], (M, m, ultima, camino))
        indices = []
        mayor = m
        for y in camino[:-1]:
            n = valor(y)//36
            c = 24*n+17
            if c > mayor:
                indices.append(n)
                mayor = c
        exigir(marcas == indices, (M, m, marcas, indices))
        registros += len(indices)
        lista, baja = exitos(m, h, M)
        caidas += baja
        if baja:
            con_caida += len(lista)
        conteos[len(lista)] += 1
        for n in lista:
            exigir(n in indices, (m, n, indices))
            x = pares[fuente(n)]
            exigir(m < x < M and x in camino and x not in adicionales, (m, x))
            adicionales.add(x)
    print(h, M, minimos, registros, len(adicionales), caidas, con_caida, sorted(conteos.items()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anchos", type=int, nargs="+", required=True)
    parser.add_argument("--factores", type=int, nargs="+", required=True)
    parser.add_argument("--plazo", type=int, required=True)
    args = parser.parse_args()
    if min(args.anchos) < 1 or min(args.factores) < 1 or args.plazo < 2:
        parser.error("Se requieren anchos y factores positivos y plazo desde dos")
    print("h M mínimos récords éxitos caídas_h éxitos_con_caída_h histograma_éxitos")
    for h in args.anchos:
        for k in args.factores:
            revisar(h, k*2**h, args.plazo)


if __name__ == "__main__":
    main()
