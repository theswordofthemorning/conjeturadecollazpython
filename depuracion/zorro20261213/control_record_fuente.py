"""Cotejar el primer exceso de cada cadena y el testigo del evento de mayor precio."""
import argparse
from array import array
from collections import defaultdict

from control_cierre_techo import valor
from control_emparejar_fuente import grafo, separar
from control_precio_minimo import aristas
from control_regreso_total import exigir, paso
from control_techo_terminal import anadir, representante
from red_finita import clasificar, indice_exterior


def revisar(M, pasos):
    pares, entrantes, _, _ = grafo((M-17)//24, -1)
    _, circuitos = separar(pares, entrantes)
    completos = {x for ciclo in circuitos for x in ciclo}
    consultas = defaultdict(list)
    cantidad = salidas = compartidas = 0
    for x in range(2, M+1):
        if any(aristas(x)):
            continue
        cantidad += 1
        s = x
        vistos = set()
        while s in pares and s not in vistos:
            vistos.add(s)
            s = pares[s]
        salida = valor(s)//36 if s not in vistos and 24*(valor(s)//36)+17 > M else None
        visita = clasificar(M, x)
        marca = visita.valor if visita.clase == "índice de fuente cerrada" else None
        exigir(salida == (None if x in completos else marca), (M, x, s, salida, visita))
        salidas += salida is not None
        if x in completos:
            continue
        y = x
        mayor = -1
        for h in range(1, pasos+1):
            n = indice_exterior(0, y)
            if n is not None and n > mayor:
                mayor, fecha = n, h-1
            c = 24*mayor+17
            if c > M:
                break
            y = paso(y)
            if y < x:
                exigir(x < c, (M, x, h))
                consultas[c].append((x, y, fecha))
    padre = array("I", [0, 1])
    for c in sorted(consultas):
        for a in range(len(padre), c+1):
            padre.append(a)
            anadir(padre, a)
        for x, y, fecha in consultas[c]:
            m = representante(padre, x)
            exigir(1 < m <= y and m == representante(padre, y), (M, c, x, y, m))
            u, v = clasificar(c-1, x), clasificar(c-1, m)
            exigir(u.fecha == fecha+2 and u.componente() == v.componente()
                   == ("índice de fuente cerrada", (c-17)//24), (x, y, u, v))
            compartidas += 1
    return cantidad, len(completos), salidas, compartidas


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--techos", type=int, nargs="+", required=True)
    parser.add_argument("--pasos", type=int, required=True)
    args = parser.parse_args()
    if min(args.techos) < 1 or args.pasos < 1:
        parser.error("Los techos y el número de pasos deben ser positivos")
    print("M, terminales mayores que uno, en circuito, salidas, caídas cotejadas")
    for M in args.techos:
        print(M, *revisar(M, args.pasos))


if __name__ == "__main__":
    main()
