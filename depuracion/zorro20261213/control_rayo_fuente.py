"""Seguir las mismas cadenas abiertas al aumentar el último índice activado."""
import argparse

from control_cierre_techo import fuente
from control_emparejar_fuente import grafo, separar
from control_regreso_total import exigir, paso


def revisar(inicio, cortes, pasos):
    pares, entradas, cierres, _ = grafo(cortes[-1], inicio)
    nivel = {fuente(n): n for n in range(cortes[-1]+1)}
    primeros = {x: y for x, y in pares.items() if nivel[x] <= inicio}
    cadenas, _ = separar(primeros, {y: x for x, y in primeros.items()})
    print("corte inicial", inicio, "cadenas con aristas", len(cadenas), "cierres al final", len(cierres))
    for n in cortes:
        activos = {x: y for x, y in pares.items() if nivel[x] <= n}
        abiertas, circuitos = separar(activos, {y: x for x, y in activos.items()})
        en_circuito = {x: i for i, c in enumerate(circuitos) for x in c}
        en_cadena = {x: i for i, c in enumerate(abiertas) for x in c}
        cubiertas = 0
        destinos = set()
        pendientes = []
        for c in cadenas:
            x = c[0]
            if x in en_circuito:
                exigir(all(en_circuito[y] == en_circuito[x] for y in c), (x, n))
                cubiertas += 1
                destinos.add(en_circuito[x])
            else:
                exigir(all(en_cadena[y] == en_cadena[x] for y in c), (x, n))
                pendientes.append(x)
        print("hasta", n, "incorporadas a circuitos", cubiertas, "circuitos distintos",
              len(destinos), "pendientes", len(pendientes))
    llegan = 0
    for x in pendientes:
        y = x
        for _ in range(pasos):
            if y == 1:
                break
            y = paso(y)
        llegan += y == 1
    print("pendientes cuyo primer nodo llega a 1 en hasta", pasos, "pasos", llegan)
    exigir(len(entradas) == len(pares), "La correspondencia debe ser inyectiva")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inicio", type=int, required=True)
    parser.add_argument("--cortes", type=int, nargs="+", required=True)
    parser.add_argument("--pasos", type=int, required=True)
    args = parser.parse_args()
    if not 0 <= args.inicio < min(args.cortes) or args.pasos < 1:
        parser.error("Indicar un inicio anterior a los cortes y un número positivo de pasos")
    revisar(args.inicio, sorted(set(args.cortes)), args.pasos)


if __name__ == "__main__":
    main()
