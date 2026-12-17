"""Reproducir el potencial y contrastar el traslado con rutas completas."""
import argparse
from collections import Counter
from control_persistencia import fin
from control_regreso_total import exigir, paso


def candidata(a):
    if a % 16 == 11 or a % 32 == 23:
        return True
    if a % 16 == 3:
        b = 6*(a//16)+1
        return b % 16 == 11 or b % 32 in (19, 23)
    return False


def potencial():
    cifras = [0]*256
    for i in range(1, 513):
        otras = [max(0, 3*int(candidata(a))-1+max(cifras[paso(a) % 128::128]))
                 for a in range(256)]
        if otras == cifras:
            break
        cifras = otras
    for a in range(512):
        exigir(3*candidata(a)+cifras[paso(a) % 256] <= 1+cifras[a % 256] <= 5, a)
    print("potencial", i, max(cifras), sum(x*8**j for j, x in enumerate(cifras)))


def bajadas(a):
    if a % 2 == 0:
        yield "P", a//2
    if a > 1 and a % 4 == 1:
        yield "D", (3*a+1)//4
    if a % 3 == 2:
        yield "R", (2*a-1)//3
    if a > 1 and a % 2 == 1 and fin(a) % 4 == 1:
        yield "V", a//2


def probar(limite, pasos):
    casos = Counter()
    plazos = dict(P=1, D=2, R=0, V=1)
    for a in range(1, limite+1):
        visto = {}
        x = a
        for i in range(pasos+3):
            pila = [x]
            while pila:
                u = pila.pop()
                if u in visto:
                    continue
                visto[u] = i
                pila.extend(v for _, v in bajadas(u))
            x = paso(x)
        for letra, b in bajadas(a):
            for j in range(pasos+1):
                exigir(b in visto and visto[b] <= j+plazos[letra], (a, j, letra, b))
                casos[letra] += 1
                b = paso(b)
    print("traslado", limite, pasos, sorted(casos.items()), sum(casos.values()))


if __name__ == "__main__":
    analizador = argparse.ArgumentParser()
    analizador.add_argument("limite", type=int)
    analizador.add_argument("pasos", type=int)
    opciones = analizador.parse_args()
    potencial()
    probar(opciones.limite, opciones.pasos)
