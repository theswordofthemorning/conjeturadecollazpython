"""Censo por candidato positivo m>=2. Cada clase puede acabar en un intervalo finito."""

import argparse
from collections import Counter

from cotejar_brecha import paso


def clases_sin_descenso(plazo):
    # m = inicio + 2^j q con q>=0. Su imagen es valor + pendiente*q.
    pila = [(0, 2, 2, 1, None)]
    while pila:
        j, inicio, valor, pendiente, tope = pila.pop()
        periodo = 1 << j
        if pendiente < periodo:
            limite = (periodo*valor - pendiente*inicio) // (periodo-pendiente)
            tope = limite if tope is None else min(tope, limite)
        if tope is not None and inicio > tope:
            continue
        if j == plazo:
            yield inicio, tope
            continue
        for bit in (0, 1):
            v = valor + bit*pendiente
            pila.append((j+1, inicio + bit*periodo, paso(v),
                         pendiente * (3 if v % 2 else 1), tope))


def prefijo(inicio, periodo, plazo):
    camino = []
    x, a = inicio, periodo
    for j in range(plazo+1):
        camino.append((x, a))
        if j != plazo:
            assert a % 2 == 0
            a = a//2 * (3 if x % 2 else 1)
            x = paso(x)
    return camino


def encuentros(m, periodo, tope, plazo, signo):
    x = (m-signo)//9
    trayectoria_m = prefijo(m, periodo, plazo)
    trayectoria_x = prefijo(x, periodo//9, plazo)
    if trayectoria_m[-1] == trayectoria_x[-1]:
        return True, set()
    individuales = set()
    for v, a in trayectoria_x:
        if v < m and a <= periodo:
            continue
        for w, b in trayectoria_m:
            if a == b:
                # Dos pendientes iguales exigen tiempos iguales y ventaja compensada.
                # Una igualdad literal así persistiría hasta el último paso.
                assert v != w
                continue
            q, resto = divmod(w-v, a-b)
            if resto == 0 and q >= 0 and (tope is None or m+q*periodo <= tope):
                individuales.add(m+q*periodo)
    return False, individuales


def contar(plazo, predecesores):
    periodo = 1 << plazo
    modulo = 9*periodo
    inverso = pow(periodo, -1, 9)
    filas = {r: Counter() for r in range(9)}
    ejemplos = {r: set() for r in range(9)}
    for inicio, tope in clases_sin_descenso(plazo):
        for r in range(9):
            m = inicio + periodo * (((r-inicio)*inverso) % 9)
            if tope is not None and m > tope:
                continue
            fila = filas[r]
            cuantas = 1 if tope is None else (tope-m)//modulo+1
            unidad = 'clases' if tope is None else 'puntos'
            fila['descenso_'+unidad] += cuantas
            if r in (1, 8):
                signo = 1 if r == 1 else -1
                entero, sueltos = encuentros(m, modulo, tope, plazo, signo)
            else:
                entero, sueltos = False, set()
            if entero:
                fila['extra_'+unidad] += cuantas
            fila['extra_sueltos'] += len(sueltos)
            ejemplos[r].update(sueltos)
            if entero or (predecesores and (r % 3 == 2 or r == 4)):
                continue
            fila['todos_'+unidad] += cuantas
            fila['todos_excluir'] += len(sueltos)
    return filas, ejemplos


def testigos_predecesores():
    # Las dos fórmulas de inversa se prueban simbólicamente en la nota.
    for k in range(257):
        m = 3*k + 2
        q = (2*m-1)//3
        assert q < m and paso(q) == m
        m = 9*k+4
        q = (8*m-5)//9
        assert q < m and paso(paso(paso(q))) == m


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--plazo", type=int, required=True)
    p.add_argument("--predecesores", action="store_true")
    args = p.parse_args()
    if args.plazo < 0:
        p.error("El plazo debe ser no negativo.")
    testigos_predecesores()
    filas, ejemplos = contar(args.plazo, args.predecesores)
    print("modulo", 9 << args.plazo, "t", args.plazo, "predecesores", args.predecesores)
    print("r  sin_descenso(clases,puntos)  extra_equilibrado(clases,puntos)  extra_libre(puntos)  vivos(clases,puntos,excluir)")
    for r, fila in filas.items():
        print(r, *(fila[k] for k in ('descenso_clases','descenso_puntos','extra_clases',
            'extra_puntos','extra_sueltos','todos_clases','todos_puntos','todos_excluir')))
        if ejemplos[r]:
            print("ejemplos libres", sorted(ejemplos[r])[:12])
