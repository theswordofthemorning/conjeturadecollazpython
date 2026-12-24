"""Comprobación de los mínimos de ciclo del mapa S de signo menos.

La criba levanta residuos binarios con NumPy. Los recorridos grandes y
el control directo usan enteros de Python. No se importan otros barridos.
"""

import argparse
from collections import Counter

import numpy as np


MAXIMO = (1 << 64) - 1


def exige(prueba, *datos):
    if not prueba:
        raise ValueError(datos)


def paso(x):
    return (3 * x - 1) // 2 if x % 2 else x // 2


def recorrido(i, techo):
    x = pico = i
    for j in range(1, techo + 1):
        x = paso(x)
        pico = max(pico, x)
        if x <= i:
            return x, j, pico
    raise ValueError(("sin bajar ni volver", i, x, techo))


def literal(n, techo):
    total = maximo = pico = desbordes = 0
    ciclos = []
    for i in range(1, n + 1):
        x = i
        ancho = False
        for j in range(1, techo + 1):
            if x > pico:
                pico, grande = x, i
            ancho |= x % 2 == 1 and x > MAXIMO // 3
            x = paso(x)
            if x <= i:
                break
        exige(x <= i, i, x, techo)
        if x == i:
            c = []
            for _ in range(j):
                c.append(x)
                x = paso(x)
            ciclos.append(c)
        total += j
        desbordes += int(ancho)
        if j > maximo:
            maximo, largo = j, i
    print("limite", n, "pasos", techo)
    for c in ciclos:
        print("ciclo", c[0], len(c), *c)
    print("maximo_pasos", maximo, "inicio", largo)
    print("valor_maximo", pico, "inicio", grande)
    print("pasos", total, "con_128_bits", desbordes)
    print("ciclos", len(ciclos), "descensos", n - len(ciclos))


def palabras(bits):
    # Cada paridad posible aparece en uno de los dos hijos.
    vivos = Counter({0: 1})
    tabla = []
    for j in range(1, bits + 1):
        hijos = Counter()
        for a, n in vivos.items():
            for b in (a, a + 1):
                if 3 ** b >= 2 ** j:
                    hijos[b] += n
        vivos = hijos
        tabla.append(sum(vivos.values()))
    return tabla


def termina(origen, valor, bits, techo, vistos, anchos):
    # Un mínimo nunca baja, y después del corte debe volver.
    # Un retorno observado aisladamente podría venir de otro punto
    # del ciclo. Por ello se comprueba de nuevo desde el primer paso.
    j = bits
    while len(origen):
        marca = valor <= origen
        vistos.update(map(int, origen[valor == origen]))
        origen, valor = origen[~marca], valor[~marca]
        if not len(origen):
            break
        exige(j < techo, j, origen[:8], valor[:8])
        es_impar = (valor & 1) != 0
        grande = (valor > MAXIMO // 3) & es_impar
        if np.any(grande):
            for i, x in zip(origen[grande], valor[grande]):
                i, x = int(i), int(x)
                y = i
                for _ in range(j):
                    y = paso(y)
                exige(x == y, i, x, y)
                fin, pasos, pico = recorrido(i, techo)
                anchos.append((i, j, x, pasos, pico))
                if fin == i:
                    vistos.add(i)
            origen = origen[~grande]
            valor = valor[~grande]
            es_impar = es_impar[~grande]
        valor[es_impar] = 3 * valor[es_impar] - 1
        valor >>= 1
        j += 1


def criba(bits, bloque, techo):
    exige(1 <= bits <= 38 and 2 * 3 ** bits < MAXIMO, bits)
    exige(bloque > 0 and techo > bits, bloque, techo)
    ceros = np.zeros(1, dtype=np.uint64)
    pendientes = [(0, ceros, ceros, ceros + 1)]
    cantidad = [0] * bits
    anchos, vistos = [], set()
    while pendientes:
        j, i, y, c = pendientes.pop()
        if j == bits:
            termina(i, y, bits, techo, vistos, anchos)
            continue
        # Invariante y=S^j(i), c=3^w. El alto i+2^j tiene salida
        # y+c y el mismo peso en esos j pasos.
        u = np.concatenate((i, i + (1 << j)))
        v = np.concatenate((y, y + c))
        w = np.concatenate((c, c))
        impares = (v & 1) != 0
        v[impares] = 3 * v[impares] - 1
        v >>= 1
        w[impares] *= 3
        sigue = w >= 1 << (j + 1)
        u, v, w = u[sigue], v[sigue], w[sigue]
        cantidad[j] += len(u)
        for b in range(0, len(u), bloque):
            lote = slice(b, b + bloque)
            pendientes.append((j + 1, u[lote], v[lote], w[lote]))
    exige(cantidad == palabras(bits), cantidad, palabras(bits))
    print("bits", bits, "bloque", bloque, "techo", techo)
    print("supervivientes", *cantidad)
    print("candidatos", *sorted(vistos))
    for i in sorted(vistos):
        fin, n, _ = recorrido(i, techo)
        if fin == i:
            print("minimo", i, "periodo", n)
    for datos in sorted(anchos):
        print("amplio", *datos)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--bits", type=int, required=True)
    p.add_argument("--bloque", type=int, required=True)
    p.add_argument("--techo", type=int, required=True)
    p.add_argument("--literal", action="store_true")
    a = p.parse_args()
    if a.literal:
        exige(1 <= a.bits <= 32 and a.techo > 0, a.bits, a.techo)
        literal(1 << a.bits, a.techo)
    else:
        criba(a.bits, a.bloque, a.techo)


if __name__ == "__main__":
    main()
