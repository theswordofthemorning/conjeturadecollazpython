"""Reconstruir dos redes con la lista y comparar sus mínimos con el censo."""
import argparse
from pathlib import Path

from control_derechas import elegido
from control_regreso_total import exigir
from reloj_terminales import recorrido


def cotejar(datos, h):
    L, H = 2 << h, 6*h//5
    padre = {}

    def raiz(t):
        while padre[t] != t:
            padre[t] = padre[padre[t]]
            t = padre[t]
        return t

    def agregar(v):
        valor = 81*(v//2)+20 if v % 2 else 9*(v//2)+2
        lista, _, _ = recorrido(valor, H)
        p = lista[0]
        padre.setdefault(p, p)
        a = raiz(p)
        for s in lista[1:]:
            padre.setdefault(s, s)
            b = raiz(s)
            if a != b:
                if a > b:
                    a, b = b, a
                padre[b] = a
        return p

    def marcar():
        minimos = {}
        for v, s in enumerate(antiguos):
            if elegido(v):
                minimos.setdefault(raiz(s), v)
        return minimos

    antiguos = [agregar(v) for v in range(2*L)]
    base = marcar()
    cantidad = len(padre)
    anterior = filas = 0
    with (datos/f"{h}.hojas").open() as f:
        for linea in f:
            s, u = map(int, linea.split())
            exigir(s > anterior and base.get(raiz(s), 2*L) == u, (h, s, u))
            anterior = s
            filas += 1
    exigir(filas == cantidad, (h, filas, cantidad))
    pendientes = {v: base[raiz(s)] for v, s in enumerate(antiguos)
                  if L <= base.get(raiz(s), -1) < 2*L}
    for v in range(2*L, 4*L):
        agregar(v)
    grande = marcar()
    casos = bajan = 0
    with (datos/f"{h}.lados").open() as f:
        for linea in f:
            v, w, _, _, u, *_ = map(int, linea.split())
            exigir(pendientes.pop(v) == w and grande[raiz(antiguos[v])] == u, (h, v, w, u))
            if v == w:
                casos += 1
                bajan += u < w
    exigir(not pendientes, h)
    print(h, H, 4*L, cantidad, len(padre), casos, bajan, flush=True)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("datos", type=Path)
    p.add_argument("--desde", required=True, type=int)
    p.add_argument("--hasta", required=True, type=int)
    args = p.parse_args()
    if not 13 <= args.desde <= args.hasta <= 20:
        p.error("el censo de referencia admite alturas entre 13 y 20")
    for h in range(args.desde, args.hasta+1):
        cotejar(args.datos, h)


if __name__ == "__main__":
    main()
