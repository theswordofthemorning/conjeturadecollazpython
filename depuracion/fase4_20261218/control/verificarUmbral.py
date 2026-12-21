"""Cotejo literal de las primeras fechas y los árboles de testigos.

Sin importar el generador, recorrer las órbitas de todos los impares bajos.
Se aprovecha la lista de destinos sobre los que hay algo que verificar.
"""
from argparse import ArgumentParser
from collections import defaultdict
import json
from pathlib import Path


def recorrer(x, n):
    y, valor = x, x
    for i in range(1, n+1):
        if y & 1:
            valor *= 3
            y = 3*y+1
        y >>= 1
        if y <= 2:
            break
        yield i, y, valor


def hojas(consultas, d, y, meta, cadena):
    # Pila con primero la rama par, luego el padre impar cuando existe.
    pila = [(d, y, meta)]
    for caracter in cadena:
        k, z, c = pila.pop()
        assert z >= 3
        if caracter == "1":
            assert k > 0
            if z%3 == 2:
                pila.append((k-1, (2*z-1)//3, c//3))
            pila.append((k-1, 2*z, c))
        else:
            assert caracter == "0"
            assert (z << k) > c
            if z%3 and (z+1)*(2**k) <= c+3**k:
                consultas[z].append((k, c))
    assert not pila


def superiores(filas, limite, maximo):
    # Para probar todos los casos que deben haber muerto, se busca al
    # menos una llegada más corta por cada destino y fecha de corte.
    vistos = {d+1: b for _, b, d, _, _, _ in filas}
    metas = defaultdict(dict)
    for x in range(3, (limite-1)//3+1, 2):
        for i, y, v in recorrer(x, maximo+1):
            q = vistos.get(i, 0)
            if q > 3*x:
                c = v*(q+1)//(2*q)
                tabla = metas[y]
                tabla[i-1] = min(c, tabla.get(i-1, c))
    return metas


def recorrer_bajos(bajo, objetivos, maximo):
    precios = {z: {} for z in objetivos}
    for x in range(3, bajo+1, 2):
        for i, z, v in recorrer(x, maximo):
            if z in precios:
                tabla = precios[z]
                if i not in tabla or tabla[i] > v:
                    tabla[i] = v
    return precios


def comprobar(filas, bajo, limite):
    siguiente = 1
    ultima = -1
    consultas = defaultdict(list)
    for a, b, d, x, y, codigo in filas:
        assert a == siguiente and a <= b <= limite and d > ultima
        if not d:
            assert not codigo and not x and not y
        else:
            assert x >= 3 and x%2 and 3*x < a
            ruta = list(recorrer(x, d))
            assert len(ruta) == d
            i, z, v = ruta[-1]
            assert z == y and i == d
            hojas(consultas, d-1, y, (a+1)*v//(2*a), codigo)
        siguiente, ultima = b+1, d
    assert siguiente == limite+1
    metas = superiores(filas, limite, ultima)
    precios = recorrer_bajos(bajo, consultas.keys() | metas.keys(), ultima)
    for z, tabla in precios.items():
        tabla[0] = z
        for k, c in metas.get(z, {}).items():
            assert any(v*2**(k-i) <= c for i, v in tabla.items() if i <= k), (z, k, c)
        for k, c in consultas.get(z, ()):
            for i, v in tabla.items():
                if i <= k:
                    b = 3*(bajo+1)
                    assert (b-k+i)*v*2**(k-i) > b*c, (z, k, c, i, v)


def ejecutar():
    p = ArgumentParser()
    p.add_argument("--limite", type=int, required=True)
    p.add_argument("--bajo", type=int, required=True)
    p.add_argument("--entrada", type=Path, required=True)
    a = p.parse_args()
    assert a.limite > 0 and a.bajo > 0
    if not __debug__:
        raise ValueError("No desactivar las comprobaciones de Python")
    filas = json.loads(a.entrada.read_text(encoding="utf-8"))
    comprobar(filas, a.bajo, a.limite)
    print("q_min,q_max,primera_fecha,origen_previo,destino_previo,nodos")
    for a, b, d, x, y, arbol in filas:
        print(a, b, d, x, y, len(arbol), sep=",")


if __name__ == "__main__":
    ejecutar()
