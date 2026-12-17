"""Comprobar la primera marca desde cada nodo al retirar la flecha más cara."""
import argparse
from collections import Counter

from control_cierre_techo import fuente, valor
from control_emparejar_fuente import grafo, separar
from control_limite_cadenas import corte
from control_regreso_total import exigir, paso
from red_finita import indice_exterior


def revisar(M, plazo):
    pares, entradas, cierres, cimas = grafo((M-17)//24, -1)
    abiertos, circuitos = separar(pares, entradas)
    exigir(not cierres, cierres[:3])
    etiquetas = set()
    clases = Counter()
    demoras = Counter()
    longitudes = Counter(map(len, circuitos))
    for ciclo in circuitos:
        s = max(ciclo, key=valor)
        n = valor(s)//36
        L = 24*n+16
        exigir(n not in etiquetas and s in cimas and fuente(n) == s, (M, ciclo))
        etiquetas.add(n)
        exigir(pares[s] == min(ciclo), ciclo)
        for x in ciclo:
            exigir(x <= L, (x, L))
            h = x.bit_length()-1
            y = x
            nivel = None
            for i in range(plazo+1):
                if i == h:
                    nivel = 'alto' if y > corte(h) else 'comun'
                k = indice_exterior(L, y)
                if k is not None:
                    exigir(k == n and y > L, (x, L, k, n))
                    clases[nivel or 'temprana'] += 1
                    demoras[i] += 1
                    break
                y = paso(y)
            else:
                raise ArithmeticError((x, n, plazo))
    exigir(len(etiquetas) == len(cimas), M)
    nodos = sum(k*v for k, v in longitudes.items())
    exigir(nodos+sum(len(c)-1 for c in abiertos) == len(pares), M)
    exigir(nodos == sum(clases.values()) == sum(demoras.values()), M)
    print(M, len(circuitos), nodos, max(longitudes, default=0),
          clases['temprana'], clases['alto'], clases['comun'], max(demoras, default=0))
    print('Longitud y cantidad', sorted(longitudes.items()))


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--techos', type=int, nargs='+', required=True)
    p.add_argument('--plazo', type=int, required=True)
    a = p.parse_args()
    exigir(min(a.plazo+1, *a.techos) >= 1, vars(a))
    print('M circuitos nodos máximo temprana alto común demora_máxima')
    for M in a.techos:
        revisar(M, a.plazo)


if __name__ == '__main__':
    main()
