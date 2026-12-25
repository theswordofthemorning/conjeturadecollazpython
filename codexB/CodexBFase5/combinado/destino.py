"""Un solo destino por origen para calcular la frontera de los dos relojes.

R2098 y R2099. Se fija J justo antes del primer descenso. Cada esquina
con k<=K y d<=J tiene un representante en T^J(x) de longitud l<=J+K.
El primer descenso aporta además la esquina (J+1,0).
"""

import argparse
from bisect import bisect_left
from collections import Counter
import csv
import gzip
import json
from pathlib import Path


def exigir(condicion, nota):
    if not condicion:
        raise ValueError(nota)


def T(x):
    return (3*x+1)//2 if x%2 else x//2


def tabla():
    multiplicadores = [3**w for w in range(17)]
    saltos, firmes = [], []
    for r in range(65536):
        z, w, bien = r, 0, True
        for j in range(1, 17):
            w += z%2
            z = T(z)
            if multiplicadores[w] < 2**j:
                bien = False
        saltos.append((multiplicadores[w], z, w))
        if bien:
            firmes.append(r)
    exigir(len(firmes) == 2114, "residuos firmes a 16")
    return saltos, firmes+[r+65536 for r in firmes]


def primera(x, tope):
    v, w = [x], [0]
    for _ in range(tope):
        w.append(w[-1]+v[-1]%2)
        v.append(T(v[-1]))
        if v[-1] < x:
            return v, w
    raise ValueError(("sin descenso dentro del tope", x, tope))


def intervalo(x, Z, L):
    """Generar (l,p,y mínimo,y máximo) por peso. Sólo aritmética entera.

    y>=ceil((2x-1)/3). En las columnas grandes el intervalo de y
    tiene longitud como máximo p/3. Para el control pequeño, si falta
    el borde de R2099 se usa la desigualdad de F4-249.
    """
    minimo = (2*x+1)//3
    potencia = 1
    for p in range(1, L+1):
        potencia *= 3
        l = max(p, ((minimo*potencia-1)//Z).bit_length())
        # 2^l Z/3^p crece al aumentar l con p fijo. Con 0<=extra
        # siempre vale y<=2^l Z/3^p. En el control pequeño se usa el
        # intervalo de F4-249 cuando el camino no repite sitios.
        while l <= L:
            numerador = Z << l
            alto = min(x-1, numerador//potencia)
            bajo = max(minimo, -((p*potencia-3*numerador)//(3*potencia)))
            if bajo > alto:
                break
            yield l, p, bajo, alto
            l += 1


def borde(H):
    alta = c = 1
    for j in range(1, H+1):
        while alta < 2**j:
            alta *= 3
        c = max(c, (alta-1)//(alta-2**j), (2**j-1)//(2**j-alta//3))
    return c*H//3


def elegibles(x, l, a, b, firmes):
    if l < 16 or x <= 107:
        yield from range(a, b+1)
        return
    # R1592 y la cota borde(17)=107. Previa 17 exige los 16 prefijos.
    exigir(b-a < 65536, "se necesitaría otra vuelta de la lista binaria")
    base = a & -65536
    i = bisect_left(firmes, a-base)
    while i < len(firmes) and base+firmes[i] <= b:
        yield base+firmes[i]
        i += 1


def llega(y, l, p, x, Z, saltos):
    z = y
    while l >= 16:
        a, b, s = saltos[z & 65535]
        z = a*(z >> 16)+b
        p -= s
        l -= 16
        if z < x or not 0 <= p <= l:
            return False
    for _ in range(l):
        p -= z%2
        z = T(z)
    return p == 0 and z == Z


def recorta(v, w, y, l, p):
    J = len(v)-2
    j, k = max(J-l, 0), max(l-J, 0)
    z, peso, i = y, 0, 0
    while i < k or z != v[j]:
        if i >= k:
            j += 1
            k += 1
        peso += z%2
        z = T(z)
        i += 1
        if z < v[0]:
            return None
    exigir(0 < k <= l and j <= J and peso-w[j] == p-w[J], ("recorte", v[0], y))
    return j, k, y, w[j], peso


def calcula(x, K, tope, datos):
    saltos, firmes = datos
    v, w = primera(x, tope)
    J = len(v)-2
    Z = v[J]
    puntos = [(J+1, 0, v[-1], w[-1], 0)]
    for l, p, a, b in intervalo(x, Z, J+K):
        for y in elegibles(x, l, a, b, firmes):
            if llega(y, l, p, x, Z, saltos):
                r = recorta(v, w, y, l, p)
                if r is not None and r[1] <= K:
                    puntos.append(r)
    esquinas = []
    for r in sorted(puntos):
        if not esquinas or r[1] < esquinas[-1][1]:
            esquinas.append(r)
    return esquinas, puntos


def primero(esquinas):
    return min((max(d, k), d, k, y) for d, k, y, w, p in esquinas)


def control(lote, datos):
    cuenta = 0
    with gzip.open(lote, "rt", encoding="utf-8") as f:
        for linea in f:
            caso, x, tipo, filas = json.loads(linea)
            prev = next(obj for m, clave, estado, obj in filas if clave == "primero")
            K = 167
            esquinas, _ = calcula(x, K, 512, datos)
            actual = primero(esquinas)
            esperado = tuple(prev[c] for c in ("h", "d", "k", "y"))
            exigir(actual == esperado, (x, actual, esperado))
            cuenta += 1
    exigir(cuenta == 6800, cuenta)
    print("Primeros plazos y socios coincidentes", cuenta)


def filas(ruta):
    with ruta.open(encoding="utf-8", newline="") as f:
        return {int(r["padre"]): {k: int(v) for k, v in r.items()} for r in csv.DictReader(f)}


def nivel(punto):
    d, k, y, w, p = punto
    return max(0, p-w-2)


def revisar(x, es, puntos, anterior, K):
    # El pase de F4-251 a 389 con hasta 14 tritos tiene reloj <=414.
    compatibles = [nivel(r) for r in puntos if r[0] <= 389 and nivel(r) <= 14]
    observado = min(compatibles, default=-1)
    exigir(observado == anterior["tritos"] and x == anterior["origen"],
           ("F4-251", x, observado, anterior))
    for d, k, y, w, p in es:
        a, b, v, q = x, y, 0, 0
        for _ in range(d):
            v += a%2
            a = T(a)
        for _ in range(k):
            q += b%2
            b = T(b)
        exigir(a == b and v == w and p == q and 0 < y < x and k <= K,
               ("testigo", x, d, k))
    return observado


def generar(evidencia, salida, K, tope, datos, limite):
    base = filas(evidencia/"minimos373.csv")
    f4 = filas(evidencia/"visitasCompletas.csv")
    exigir(len(base) == len(f4) == 6800 and 688 <= K and 688 <= tope, "parámetros")
    padres = sorted(base)
    if limite:
        extremos = [min(padres, key=lambda r: base[r]["origen"]),
                    max(padres, key=lambda r: base[r]["primer_descenso"])]
        padres = sorted(set(padres[:limite]+extremos))
    mayor = max(base[r]["primer_descenso"] for r in padres)
    umbral = borde(mayor-1+K)
    exigir(min(base[r]["origen"] for r in padres) > umbral, "hace falta otra cota")
    print("Orígenes", len(padres), "reloj rival", K, "borde", umbral)
    cuentas = Counter()
    with salida.open("xb") as archivo:
        with gzip.GzipFile(filename="", fileobj=archivo, mode="wb", compresslevel=6, mtime=0) as z:
            for i, r in enumerate(padres, 1):
                x = base[r]["origen"]
                es, puntos = calcula(x, K, tope, datos)
                exigir(es[-1][0] == base[r]["primer_descenso"], ("descenso", x))
                f = revisar(x, es, puntos, f4[r], K)
                # Guardar también el menor coste ternario a fecha 389 entre los
                # visitantes comprobados, aunque su reloj no sea esquina.
                tempranos = [t for t in puntos if t[0] <= 389]
                mejor = min(tempranos, key=lambda t: (nivel(t), t), default=None)
                pl = primero(es)[0]
                cuentas["iguales_F4"] += (f >= 0)
                cuentas["cuadrado_389"] += (pl <= 389)
                cuentas["extra_reloj"] += (f < 0 and pl <= 389)
                cuentas["tarde"] += (pl > 389)
                cuentas["esquinas"] += len(es)
                # Frontera por fecha propia y cifras del índice del padre.
                # La fecha se redondea a 16 para conservar el padre.
                franjas = []
                for t in sorted(puntos, key=lambda r: (max(16,r[0]), nivel(r), r)):
                    if not franjas or nivel(t) < nivel(franjas[-1]):
                        exigir(2**t[1]*3**t[3] <= 2**t[0]*3**t[4], ("pendiente", x, t))
                        franjas.append(t)
                exigir(nivel(franjas[-1]) == 0, ("falta el descenso", x))
                fila = [r, x, es, mejor, f, franjas]
                z.write((json.dumps(fila, separators=(",", ":"))+"\n").encode())
                if i%500 == 0:
                    print("Hechos", i, cuentas["esquinas"], flush=True)
    print("Control de F4-251", dict(cuentas))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="accion", required=True)
    c = sub.add_parser("control")
    c.add_argument("--lote", type=Path, required=True)
    g = sub.add_parser("generar")
    g.add_argument("--evidencia", type=Path, required=True)
    g.add_argument("--salida", type=Path, required=True)
    g.add_argument("--reloj", type=int, required=True)
    g.add_argument("--tope", type=int, required=True)
    g.add_argument("--limite", type=int, default=0, help="ensayo parcial y dos bordes, 0 para todos")
    args = p.parse_args()
    if args.accion == "control":
        control(args.lote, tabla())
    else:
        generar(args.evidencia, args.salida, args.reloj, args.tope, tabla(), args.limite)
