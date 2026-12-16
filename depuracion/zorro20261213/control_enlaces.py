"""Cotejar las visitas desde lados pendientes y el coste de enlaces interiores."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re

from analizar_huellas import exigir, falta, origen, primero, registro


def paso(z):
    return z//2 if z % 2 == 0 else (3*z+1)//2


def puerto(k, z):
    return (z % 9 == 2 and z < 9*k+2) or (z % 81 == 20 and z < 81*k+20)


def borde(k, z):
    r, a = divmod(z, 16)
    cuatro = a == 11 and puerto(k, 27*r+20)
    s, b = divmod(z, 32)
    cinco = ((b in (22, 23) and puerto(k, 27*s+20)) or
             (b == 7 and puerto(k, 81*s+20)))
    return 4 if cuatro else 5 if cinco else 0


def itinerario(k, lado, plazo, tope):
    i, m, t = primero(k, lado, tope)
    z = origen(k, lado)
    p, ajuste, residuo = 0, 0, 0
    for j in range(i):
        exigir(not puerto(k, z), (k, lado, i, j))
        if j == plazo:
            ajuste = borde(k, z)
            residuo = z % 32
        p += z % 2
        z = paso(z)
    exigir(z == origen(m, t) and m < k, (k, lado, i, m, t))
    exigir(i >= plazo+4 and ajuste == (i-plazo if i <= plazo+5 else 0), (k, i, ajuste))
    return i, m, t, p, ajuste, residuo


def estudiar(h, plazo, ruta, tope):
    lados, pares, adelantos, cubiertos, posibles, internos, comunes = [0]*7
    piso = 2**h
    marcas, destinos, largos = Counter(), Counter(), Counter()
    red = {}
    minimo, maximo = tope+1, 0
    for linea in ruta.read_text(encoding="ascii").splitlines():
        k, _, _, _, _, _, u, v, cruce = map(int, linea.split())
        if not falta(u == 4, v == 4, cruce):
            continue
        pares += 1
        quedan = [u == 4, v == 4]
        avance = False
        for lado, grado in enumerate((u, v)):
            if grado != 4:
                continue
            lados += 1
            i, m, t, p, ajuste, residuo = itinerario(k, lado, plazo, tope)
            if ajuste:
                avance = True
                marcas[ajuste, residuo] += 1
                quedan[lado] = False
            r = p+2*lado-2*t
            permitido = r >= 0 and 3**r < 2**i < 2*3**r
            posibles += int(permitido)
            if m < piso:
                continue
            internos += 1
            comunes += int(permitido)
            minimo, maximo = min(minimo, i), max(maximo, i)
            destinos[lado, t] += 1
            exigir(permitido or h < 20 or i > 400, (k, lado, m, i, p))
            if h >= 20 and plazo >= 24:
                exigir(i >= 29, (k, lado, i))
            largo, tiempo, peso = red.get((m, t), (0, 0, 0))
            red[k, lado] = (largo+1, tiempo+i, peso+r)
            largos[largo+1] += 1
            if h >= 20 and tiempo+i <= 400:
                exigir(3**(peso+r) < 2**(tiempo+i) < 2*3**(peso+r), (k, m, tiempo+i))
                if plazo >= 24:
                    exigir(11*(peso+r)+3*(largo+1) <= 7*(tiempo+i), (k, largo, tiempo))
        adelantos += int(avance)
        cubiertos += int(not falta(*quedan, cruce))
    print(h, plazo, "por residuo", sorted(marcas.items()))
    print(pares, "parejas", adelantos, "con avance", cubiertos, "cubiertas", pares-cubiertos, "pendientes")
    print(lados, "lados", posibles, "con peso admisible", internos, "interiores", comunes, "ambas")
    print("duraciones", (minimo, maximo) if internos else None, "destinos", sorted(destinos.items()))
    print("enlaces consecutivos en la franja", sorted(largos.items()))
    return [registro("borde_huellas", h, plazo, pares, adelantos, cubiertos, cubiertos),
            registro("peso_interior", h, plazo, lados, posibles, internos, comunes)]


def contraste():
    maximo = 0
    for n in range(3, 16384):
        z = n
        for i in range(106):
            if z < n:
                maximo = max(maximo, i)
                break
            exigir(z < 9437186 or z % 9 != 2, (n, z))
            z = paso(z)
        else:
            raise ValueError(n)
    print("primer descenso hasta 16383, máximo", maximo)
    for r in range(253):
        exigir(49152*3**r <= 48898*2**((3**r).bit_length()), r)
    cortes = {}
    for j in range(28, 401):
        for r in range(253):
            if 3**r < 2**j < 2*3**r:
                exigir(j not in cortes and 7*j-11*r >= 3, (j, r))
                cortes[j] = r
    print("duraciones con coste tres", [j for j, r in cortes.items() if 7*j-11*r == 3])
    # Programación dinámica con las desigualdades de cada tramo y del total.
    candidatos = {0: 0}
    for n in range(1, 12):
        candidatos = {i+j: p+r for i, p in candidatos.items() for j, r in cortes.items()
                      if i+j <= 400 and cortes.get(i+j) == p+r}
        print(n, "enlaces, duraciones compatibles", len(candidatos), "mínimo", min(candidatos, default=None))
        if n == 10:
            exigir(candidatos == {394: 248}, candidatos)
    exigir(not candidatos, candidatos)


def ejemplo():
    # Prescribir las paridades de x y reconstruir su clase de partida módulo 2^394.
    palabra = ("1"*21+"0"+"1"+"0"*12)*6 + ("1"*28+"0"*5+"1"+"0"*12)*4
    x, z, d = 0, 0, 1
    for i, bit in enumerate(palabra):
        if z % 2 != int(bit):
            x += 2**i
            z += d
        z = paso(z)
        if bit == "1":
            d *= 3
    exigir(len(palabra) == 394 and d == 3**248, "palabra")
    k = 31*2**394 + ((x-2)*pow(9, -1, 2**394)) % 2**394
    indices = [k]
    for j in [35]*6+[46]*4:
        a = 9*k+2
        for i in range(j):
            exigir(not puerto(k, a), (i, k))
            a = paso(a)
        m, resto = divmod(a-2, 9)
        exigir(resto == 0 and 2**398 <= m < k < 2**399 and a % 81 != 20, (m, k))
        k = m
        indices.append(k)
    datos = Path(__file__).with_name("DiezEnlaces.lean").read_text()
    exigir(indices == list(map(int, re.findall(r"def k\d+ := (\d+)", datos))), "índices de Lean")
    print("diez primeras visitas entre índices de altura 398, 394 pasos y 248 impares")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--caso", nargs=3, action="append", required=True, metavar=("H_BIN", "PLAZO", "RUTA"))
    parser.add_argument("--tope", type=int, required=True)
    parser.add_argument("--cruce", type=Path, required=True)
    args = parser.parse_args()
    contraste()
    ejemplo()
    with args.cruce.open("w", encoding="utf8") as salida:
        for h, plazo, ruta in args.caso:
            for fila in estudiar(int(h), int(plazo), Path(ruta), args.tope):
                print(json.dumps(fila, ensure_ascii=False, separators=(",", ":")), file=salida)
