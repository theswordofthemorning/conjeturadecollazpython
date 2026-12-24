"""Segundo control entero independiente de la rama inversa.

Trabaja sólo con la constante del sufijo y el residuo binario del
candidato. No necesita construir el destino ni su cociente completo.
"""

import argparse
from bisect import bisect_left, bisect_right
from functools import lru_cache


def contrastar(h, bits, ancho):
    potencias = [3**i for i in range(bits+1)]
    bajos = [0]
    p = 1
    m = 0
    for j in range(1, h+1):
        if 3*p < 2**j:
            p *= 3
            m += 1
        bajos.append(m)

    @lru_cache(None)
    def tabla(requisitos):
        """Lectura directa de todas las paridades en los bits iniciales."""
        salida = []
        for z in range(2**bits):
            x = z
            peso = 0
            for piso in requisitos:
                x, paridad = divmod(x, 2)
                if paridad:
                    x = 3*x+2
                    peso += 1
                if peso < piso:
                    break
            else:
                salida.append((z, peso, x))
        return salida

    def ensayar(k, b, r, p, ancho):
        longitud = min(k, ancho)
        modulo = 1 << longitud
        v = (-r*pow(p, -1, modulo)) % modulo
        tramo = min(k-1, bits)
        if tramo == bits:
            t = tabla(tuple(b-bajos[k-j] for j in range(1, bits+1)))
        else:
            tramo = 0
            t = [(0, 0, 0)]
        minimo = v-b//3
        cantidad = 0
        for bloque in range(minimo >> tramo, (v >> tramo)+1):
            a = bloque << tramo
            izquierda = bisect_left(t, (minimo-a,))
            derecha = bisect_right(t, (v-a, bits+1))
            for pos, w, u in t[izquierda:derecha]:
                cantidad += 1
                distancia = v-a-pos
                x = u+potencias[w]*(bloque % (modulo >> tramo))
                for j in range(tramo+1, longitud+1):
                    x, paridad = divmod(x, 2)
                    if paridad:
                        x = 3*x+2
                        w += 1
                    if w < b-bajos[k-j] or w > b:
                        break
                else:
                    if longitud < k:
                        return ensayar(k, b, r, p, k)
                    origen = (v-distancia) % modulo
                    if w == b and (x << k)-p*origen == r+p*distancia:
                        raise ArithmeticError(("atajo", k, distancia))
        return cantidad

    c = 0
    p = 1
    previos = 0
    contadas = 0
    ultima = b = ensayos = 0
    for k in range(1, h+1):
        c *= 2
        if bajos[k] != previos:
            c += p
            p *= 3
            previos = bajos[k]
        if (1 << k) >= 2*p:
            ultima = k
            b = bajos[k]+1
            contadas += 1
            r = (c+2*p) % (3*p)
            ensayos += ensayar(k, b, r, 3*p, ancho)
    print("horizonte, activas, última, tritos, ensayos", h, contadas, ultima, b, ensayos)


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--horizonte", type=int, required=True)
    p.add_argument("--bits", type=int, required=True)
    p.add_argument("--ancho", type=int, required=True)
    a = p.parse_args()
    if not 1 <= a.bits <= a.ancho <= a.horizonte:
        p.error("Se requiere 1 <= bits <= ancho <= horizonte")
    contrastar(a.horizonte, a.bits, a.ancho)


if __name__ == "__main__":
    principal()
