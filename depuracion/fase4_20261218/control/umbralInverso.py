"""Calcular la primera fecha posible para cada q mediante mejoras de precio.

La tabla de orígenes acotados sólo proporciona una dirección. Cada salto
se justifica por un árbol inverso compacto que se comprueba por separado.
"""
from argparse import ArgumentParser
import json
from pathlib import Path


def paso(y):
    return (3*y+1)//2 if y%2 else y//2


def cambios(libro, bajo, limite, tope):
    # Libro de mínimos normalizados estrictamente nuevos por destino.
    # Descartar una llegada dominada sigue siendo válido al prolongarla.
    vivos = {x: (x, x) for x in range(3, bajo+1, 2)}
    filas = []
    for k in range(1, tope+2):
        nueva = {}
        for z, (num, x) in vivos.items():
            y = paso(z)
            if y <= 2:
                continue
            v = 3*num if z%2 else num
            if y in libro:
                i, a = libro[y][-1]
                if a << (k-i) <= v:
                    continue
            if y not in nueva or v < nueva[y][0]:
                nueva[y] = v, x
        # Primero se comparan sólo las longitudes estrictamente menores.
        critico, testigo = limite+1, None
        for y, (v, x) in nueva.items():
            if y in libro:
                i, a = libro[y][-1]
                previo = a << (k-i)
            else:
                previo = y << k
            q = max(3*x+1, v//(previo-v)+1)
            if q < critico:
                critico, testigo = q, (x, y, v)
            libro.setdefault(y, []).append((k, v))
        if filas:
            assert critico >= filas[-1][0]
        filas.append((critico, testigo))
        if critico > limite:
            return filas
        vivos = nueva
    raise ValueError("Aumentar la fecha máxima, la tabla no se ha cerrado")


def supera(libro, bajo, d, y, corte):
    # Prueba de M_d(y)>corte. Si se toca un origen pequeño,
    # el trozo que lo precede sólo puede sumar una fracción acotada.
    v = y << d
    if v <= corte:
        return False
    if y%3 == 0 or v+(1 << d)-3**d > corte:
        return True
    b = 3*(bajo+1)
    basta = b*(v-corte) > d*v
    for i, a in libro.get(y, ()):
        if i > d:
            break
        w = a << (d-i)
        if w <= corte:
            return False
        if b*(w-corte) <= (d-i)*w:
            basta = False
    return basta


def arbol(libro, bajo, d, y, corte, marcas):
    # 0 = hoja comprobable, 1 = invertir otro paso.
    if supera(libro, bajo, d, y, corte):
        marcas.append("0")
        return
    if d == 0 or y << d <= corte:
        raise ValueError(f"Testigo insuficiente en d={d}, y={y}, corte={corte}")
    marcas.append("1")
    arbol(libro, bajo, d-1, 2*y, corte, marcas)
    if y%3 == 2:
        arbol(libro, bajo, d-1, (2*y-1)//3, corte//3, marcas)


def ejecutar():
    p = ArgumentParser()
    p.add_argument("--limite", type=int, required=True)
    p.add_argument("--bajo", type=int, required=True)
    p.add_argument("--fecha", type=int, required=True)
    p.add_argument("--salida", type=Path, required=True)
    a = p.parse_args()
    assert 0 < a.limite <= 3*a.bajo and a.fecha >= 0
    if not __debug__:
        raise ValueError("No desactivar las comprobaciones de Python")
    libro = {}
    filas = cambios(libro, a.bajo, a.limite, a.fecha)
    certificado = []
    print("q_min,q_max,primera_fecha,origen_previo,destino_previo,nodos")
    primero = 1
    for d, (q, _) in enumerate(filas):
        if q == primero:
            continue
        marcas = []
        if d:
            x, y, v = filas[d-1][1]
            assert filas[d-1][0] == primero
            arbol(libro, a.bajo, d-1, y, (primero+1)*v//(2*primero), marcas)
        else:
            x = y = 0
        certificado.append([primero, q-1, d, x, y, "".join(marcas)])
        print(primero, q-1, d, x, y, len(marcas), sep=",")
        primero = q
    assert primero == a.limite+1
    a.salida.write_text(json.dumps(certificado, indent=2)+"\n", encoding="utf-8")


if __name__ == "__main__":
    ejecutar()
