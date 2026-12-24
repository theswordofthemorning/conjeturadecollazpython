"""Decisión exacta en la rama inversa del atajo T para un horizonte H.

Los pesos se cuentan antes de la visita de destino. Se pregunta por la
menor k > 0 con T^k(x)=y y 3^w > 2^k. En la primera hora sólo se requieren
palabras con todos los prefijos firmes. Todas las divisiones son enteras.
"""

import argparse
import csv
from bisect import bisect_left, bisect_right
from pathlib import Path


def exigir(valor, *datos):
    if not valor:
        raise ArithmeticError(datos)


def pisos(largo):
    """m_j = primer exponente que da 3^m_j >= 2^j."""
    p, m = 1, 0
    pesos = [0]
    for j in range(1, largo+1):
        if p < 1 << j:
            m += 1
            p *= 3
        pesos.append(m)
    return pesos


def construir(largo, pesos):
    """H+1 pasos invertidos con pesos cero en i=0 y m_i-1 en i>0."""
    a, v = 0, 1
    for i in range(1, largo+1):
        a *= 2
        if 3*v < 1 << i:
            a += v
            v *= 3
    exigir(v == 3**(pesos[largo]-1), "peso final")
    base = (a*pow(1 << largo, -1, v)) % v
    y = base+v*(1 << 64)
    u = y
    b = 0
    for j in range(1, largo+1):
        if pesos[j]-1 > b:
            u, resto = divmod(2*u-1, 3)
            exigir(resto == 0, "inversa", j)
            b += 1
        else:
            u *= 2
        exigir(b == pesos[j]-1, "peso de sufijo", j)
    exigir((1 << largo)*y == v*u+a, "identidad")
    return y


def firmes(largo, pesos):
    """Residuos que pasan cada prueba de peso, incluso la última."""
    # Al activar el bit i se conservan las paridades anteriores y la
    # visita i aumenta en 3^w. Se genera sólo a partir de prefijos firmes.
    fila = [(0, 0, 0)]
    for i in range(largo):
        siguiente = []
        for r, z, b in fila:
            for j in (0, 1):
                u = z+j*(3**b)
                w = b+(u & 1)
                if w >= pesos[i+1]:
                    siguiente.append((r+(j << i), (3*u+1)//2 if u & 1 else u//2, w))
        fila = siguiente
    return sorted(x[0] for x in fila)


def ventanas(y, h, pesos):
    """Para las horas activas emite (k, peso, suelo de 2^k y / 3^peso)."""
    p, v, resto = 1, y, 0
    for k in range(1, h+1):
        resto *= 2
        v *= 2
        if pesos[k] != pesos[k-1]:
            v, c = divmod(v, 3)
            resto += c*p
            p *= 3
        if resto >= p:
            resto -= p
            v += 1
        if 2*p <= 3*(1 << k):
            exigir(0 <= resto < p, "resto", k)
            yield k, pesos[k], v


def candidatos(a, b, bits, residuos):
    modulo = 1 << bits
    # Se devuelve la distancia al extremo superior. Así sólo se usa
    # el entero grande en caso de sobrevivir al examen de los bits bajos.
    posicion = b % modulo
    a = posicion-(b-a)
    b = posicion
    for vuelta in range(a//modulo, 1):
        inicio = vuelta << bits
        izquierda = bisect_left(residuos, a-inicio)
        derecha = bisect_right(residuos, b-inicio)
        for i in range(izquierda, derecha):
            yield b-(inicio+residuos[i])


def revisa(distancia, bajo, v, y, k, pesos):
    """Las primeras paridades se leen con enteros cortos.

    Un descarte por prefijo se decide con tantos bits bajos del origen
    como pasos se den. Un superviviente se comprueba en el entero completo.
    """
    corto = min(k, 448)
    u = (bajo-distancia) & ((1 << corto)-1)
    b = 0
    for i in range(1, corto+1):
        if u & 1:
            b += 1
            u = (3*u+1) >> 1
        else:
            u >>= 1
        if (b > pesos[k] or b+k-i < pesos[k] or
                (i < k and b <= pesos[k]-pesos[k-i])):
            return i, False
    u, b = v-distancia, 0
    for i in range(1, k+1):
        if u & 1:
            b += 1
            u = (3*u+1) >> 1
        else:
            u >>= 1
        if (b > pesos[k] or b+k-i < pesos[k] or
                (i < k and b <= pesos[k]-pesos[k-i])):
            return i, False
    return k, u == y and b == pesos[k]


def mapa(h, bits, salto):
    pesos = pisos(h+1)
    y = construir(h+1, pesos)
    exigir(h*(1 << h) < y, "tamaño")
    residuos = firmes(bits, pesos)
    horas = brutos = filtrados = maximo = largos = ultima = cupo = 0
    resultados = []
    for k, b, v in ventanas(y, h, pesos):
        while len(resultados)*salto+salto < k:
            resultados.append((min(h, (len(resultados)+1)*salto), horas, ultima, cupo,
                               brutos, filtrados, maximo, largos))
        ultima, cupo = k, b
        horas += 1
        # El precio en unidades de origen es a lo sumo un tercio por impar.
        a = v-b//3
        brutos += v-a+1
        lista = range(b//3+1) if k < bits else candidatos(a, v, bits, residuos)
        bajo = v & ((1 << 448)-1)
        for distancia in lista:
            filtrados += 1
            plazo, llega = revisa(distancia, bajo, v, y, k, pesos)
            maximo = max(maximo, plazo)
            largos += int(plazo > 144)
            exigir(not llega, "primera llegada", k, distancia)
    while len(resultados)*salto < h:
        resultados.append((min(h, (len(resultados)+1)*salto), horas, ultima, cupo,
                           brutos, filtrados, maximo, largos))
    print("horizonte, bits del destino, restos prefijados", h, y.bit_length(), len(residuos))
    print(resultados[-1])
    return resultados


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--horizonte", type=int, required=True)
    p.add_argument("--bits", type=int, required=True)
    p.add_argument("--salto", type=int, required=True)
    p.add_argument("--salida", type=Path, required=True)
    a = p.parse_args()
    if not 1 <= a.bits <= a.horizonte or a.salto < 1:
        p.error("Se requiere 1 <= bits <= horizonte y salto positivo")
    datos = mapa(a.horizonte, a.bits, a.salto)
    with a.salida.open("w", encoding="utf-8", newline="") as f:
        salida = csv.writer(f, lineterminator="\n")
        salida.writerow(("plazo", "horas", "ultima", "tritos", "en_intervalos",
                         "tras_filtro", "maximo_pasos", "mas_de_144"))
        salida.writerows(datos)


if __name__ == "__main__":
    principal()
