"""Seguir cadenas hasta su incorporación a circuitos usando sólo salidas y mínimos."""
import argparse
from array import array
from collections import Counter

from control_cierre_techo import destino, fuente
from control_emparejar_fuente import grafo, separar
from control_regreso_total import exigir, paso
from red_finita import indice_exterior


def ultimo_indice(m, pasos):
    x = m
    ultimo = -1
    for i in range(pasos+1):
        if x == 1:
            exigir(m <= 24*ultimo+17, (m, ultimo))
            return ultimo
        n = indice_exterior(0, x)
        if n is not None:
            ultimo = max(ultimo, n)
        x = paso(x)
    raise ValueError(("Llegada fuera del control", m, pasos))


def resolver(inicio, hasta, pasos, cortes):
    # -1 representa la componente del 1. El ensayo se detiene ante un cierre.
    salidas = array("q")
    abiertas = {}
    plazos = {}
    terminadas = {}
    longitudes = Counter()
    circuitos = 0
    tope = hasta
    for n in range(hasta+1):
        j = destino(n)
        k = -1 if j is None else j
        while 0 <= k < n:
            k = salidas[k]
        exigir(k != n, ("cierre", n))
        salidas.append(k)
        a, largo, etiquetas = abiertas.pop(n, (fuente(n), 0, ()))
        b, resto, pendientes = abiertas.get(k, (1 if k < 0 else fuente(k), 0, ()))
        exigir(a != b, (n, a, b))
        if a > b:
            if etiquetas:
                circuitos += 1
                longitudes[largo+1] += 1
                for m in etiquetas:
                    exigir(n <= plazos[m] and m not in terminadas, (n, m, plazos[m]))
                    terminadas[m] = n
        else:
            exigir(k > n, (n, k))
            abiertas[k] = (a, largo+1+resto, etiquetas+pendientes)
        if n == inicio:
            pares, entradas, cierres, _ = grafo(inicio, inicio)
            cadenas, _ = separar(pares, entradas)
            exigir(not cierres and len(cadenas) == len(abiertas), n)
            for camino in cadenas:
                m = camino[0]
                plazos[m] = ultimo_indice(m, pasos)
            for u, (m, longitud, _) in abiertas.items():
                exigir(m in plazos, (n, u, m))
                abiertas[u] = (m, longitud, (m,))
            esperado = {c[0]: (c[-1], len(c)-1) for c in cadenas}
            exigir(esperado == {m: (fuente(u), l) for u, (m, l, _) in abiertas.items()}, n)
            tope = max(plazos.values(), default=inicio)
            print("cadenas iniciales", len(plazos), "mayor cota de índice", tope, flush=True)
        if n in cortes:
            print("hasta", n, "incorporadas", len(terminadas),
                  "circuitos distintos", circuitos, flush=True)
        if n >= inicio and (len(terminadas) == len(plazos) or n >= tope):
            break
    exigir(len(terminadas) == len(plazos), (n, len(terminadas), len(plazos)))
    print("último índice necesario", n, "altura", 24*n+17, "orígenes finales",
          *sorted(m for m in plazos if terminadas[m] == n))
    print("circuitos distintos", circuitos, "longitud máxima", max(longitudes, default=0),
          "antes de la cota", sum(terminadas[m] < plazos[m] for m in plazos))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inicio", type=int, required=True)
    parser.add_argument("--hasta", type=int, required=True)
    parser.add_argument("--pasos", type=int, required=True)
    parser.add_argument("--cortes", type=int, nargs="+", required=True)
    args = parser.parse_args()
    if not 0 <= args.inicio < min(args.cortes) <= max(args.cortes) <= args.hasta or args.pasos < 1:
        parser.error("Usar cortes posteriores al inicio y dentro del límite, con pasos positivos")
    resolver(args.inicio, args.hasta, args.pasos, set(args.cortes))


if __name__ == "__main__":
    main()
