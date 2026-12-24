"""Un destino sin rival y sus cambios de un trito para el atajo T.

Las fechas empiezan en cero. Un testigo de hora k es un x < z con
T^k(x) = z. El certificado negativo usa la lista corta de R1841 y la
condición de peso necesaria a una primera hora. El positivo se evalúa
por pasos y la minimalidad se contrasta por inversión en plazos cortos.
"""

import argparse
import csv
from pathlib import Path


def exige(condicion, *datos):
    if not condicion:
        raise ArithmeticError(datos)


def trayectoria(x, k):
    for _ in range(k):
        x = (3*x+1)//2 if x % 2 else x//2
    return x


def destino(h):
    """Pesos de la trayectoria invertida en el orden i = 1, ..., h."""
    v = 1
    a = 0
    for i in range(1, h+1):
        a *= 2
        if 3*v < 1 << i:
            a += v
            v *= 3
    modulo = 3*v
    y = (a*pow(1 << h, -1, modulo)) % modulo
    return y+modulo*max(1 << 64, h+1)


def ausencia(n, h):
    """Ensaya todos los posibles primeros testigos de R1841 para y = n."""
    exige(n > h*(1 << h), "umbral", h)
    potencia, b = 1, 0
    probados = pasos = 0
    for k in range(1, h+1):
        if potencia < 1 << k:
            potencia *= 3
            b += 1
        if 2*potencia > 3*(1 << k):
            continue
        exige((1 << k) < potencia and potencia < 3*(1 << k), "peso", k)
        v = (n << k)//potencia
        salto = 2 if k == 1 else 4
        for x in range(v-(v+1) % salto, v-b//3-1, -salto):
            probados += 1
            y = x
            for _ in range(k):
                pasos += 1
                y = ((3*y+1) if y & 1 else y) >> 1
                if y < n:
                    break
            exige(y != n, "llegada a la base", k, x)
    return probados, pasos


def inversa(z, plazo):
    capa = {z}
    for i in range(1, plazo+1):
        capa = {y*2 for y in capa} | {(2*y-1)//3 for y in capa if y % 3 == 2}
        if min(capa) < z:
            return i
    return None


def cambios(n, h, corto):
    """El camino sigue hacia atrás y sólo se desvía en el último paso."""
    u, p, b = n, 1, 0
    for k in range(1, h+1):
        if 2*p <= 1 << k and 1 << k < 3*p:
            c = next(c for c in range(3) if (u+(c << (k-1))) % 3 == 2)
            z = n+c*p
            x = (2*u+(c << k)-1)//3
            exige(c in (1, 2) and 0 < x < z, "origen", k, c)
            exige(trayectoria(x, k) == z, "destino", k)
            exige((z-n) % p == 0 and (z-n) % (3*p) != 0, "trito", k)
            if k <= corto:
                exige(inversa(z, k) == k, "doble control", k)
            yield k, b+1, c
        if 3*p < 1 << k:
            v, resto = divmod(2*u-1, 3)
            exige(resto == 0, "paso impar", k)
            p *= 3
            b += 1
        else:
            v = 2*u
        exige(trayectoria(v, 1) == u, "paso inverso", k)
        exige(p < 1 << k < 3*p, "exponente", k)
        u = v


def historicas(archivo, activas):
    pares = 0
    with archivo.open(encoding="utf-8") as f:
        for fila in csv.DictReader(f):
            for par in fila["pares"].split():
                d, k = map(int, par.split("/"))
                if k == 0 or k == d:
                    continue
                exige((k-d if k > d else d-k+1) in activas, "esquina", d, k)
                pares += 1
    return pares


def calendario(h):
    """Contraste por la primera potencia de tres no menor que dos a la k."""
    p = 1
    for k in range(1, h+1):
        if p < 1 << k:
            p *= 3
        if 2*p <= 3*(1 << k):
            yield k


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--reloj", type=int, required=True)
    p.add_argument("--inversa", type=int, required=True)
    p.add_argument("--historicas", type=Path, required=True)
    p.add_argument("--salida", type=Path, required=True)
    a = p.parse_args()
    if not 1 <= a.inversa <= a.reloj or a.reloj < 80:
        p.error("Se requiere 1 <= inversa <= reloj y reloj >= 80 para el censo histórico")
    n = destino(a.reloj)
    ensayos, pasos = ausencia(n, a.reloj)
    exige(inversa(n, a.inversa) is None, "base")
    datos = list(cambios(n, a.reloj, a.inversa))
    activas = {k for k, _, _ in datos}
    exige(activas == set(calendario(a.reloj)), "calendario")
    print("plazo, bits, ensayos, pasos", a.reloj, n.bit_length(), ensayos, pasos)
    print("cambios, último, históricos", len(datos), datos[-1], historicas(a.historicas, activas))
    with a.salida.open("w", encoding="utf-8", newline="") as f:
        salida = csv.writer(f, lineterminator="\n")
        salida.writerow(("hora", "tritos", "cambio"))
        salida.writerows(datos)


if __name__ == "__main__":
    principal()
