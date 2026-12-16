"""Encuentros por mínimos de prefijo. Sólo usa enteros sin cota de palabra."""
import argparse
import json
from collections import Counter
from pathlib import Path

from contraste_huellas import ampliar, prefijo


def superior(a):
    n = a+1
    r = (n & -n).bit_length()-1
    return (n >> r) % 4 == 3-2*(r % 2)


def semillas(objetivo):
    s = set(objetivo)
    for b in objetivo:
        if b % 3 == 2:
            s.add((2*b-1)//3)
        if b > 1 and b % 2 and superior(b//2):
            s.add(b//2)
    return s


def unir(intervalos):
    inicio, fin = 0, -1
    for a, b in sorted(intervalos):
        if a > fin+1:
            if inicio:
                yield inicio, fin
            inicio = a
        fin = max(b, fin)
    if inicio:
        yield inicio, fin


def franjas(e, H, L, m0, y, s):
    # e = v-r, i = w-u. Para cada semilla a, las dos desigualdades
    # se convierten en (a-1)*2^i <= 3^e*(m+H) y 3^e*m <= (a+1)*2^i.
    n = 3**max(e, 0)
    d = 3**max(-e, 0)
    for z in s:
        a = (z-1)*d
        b = (z+1)*d
        # El orden binario decide sólo los casos de desigualdad estricta.
        j = max(-L, (n*m0).bit_length()-b.bit_length())
        r = min(H+2*L, (n*(y+H)).bit_length()-a.bit_length())
        if j > r:
            continue
        divisor = n << max(0, -j)
        a <<= max(0, j)
        b <<= max(0, j)
        for _ in range(j, r+1):
            bajo = max(m0, (a+divisor-1)//divisor-H)
            alto = min(y, b//divisor)
            if bajo <= alto:
                yield bajo, alto
            a *= 2
            b *= 2


def ventanas(k, H, s):
    y = 81*k-61
    base = (min(s)-1)*2**H
    if base <= 3**H*H:
        raise ValueError("La hipótesis de tamaño del mínimo no se cumple")
    m0 = max(1, H, (base-1)//3**H)
    L = 0
    while base*4**(L+1) <= (y+1)*3**(H+L+1):
        L += 1
    # Las fusiones por exponente mantienen acotada la memoria.
    total = (f for e in range(-L, H+L+1) for f in unir(franjas(e, H, L, m0, y, s)))
    return L, m0, list(unir(total))


def alcanza(z, s, menor):
    if z < menor:
        return False
    if z in s:
        return True
    if (z % 2 == 0 or not superior(z)) and alcanza(z//2, s, menor):
        return True
    if z % 4 == 1 and alcanza((3*z+1)//4, s, menor):
        return True
    return z % 3 == 2 and alcanza((2*z-1)//3, s, menor)


def candidatos(k, H, s, cuenta):
    L, m0, intervalos = ventanas(k, H, s)
    cuenta.update(dict(bajadas=L, inferior=m0, ventanas=len(intervalos),
                       enteros=sum(b-a+1 for a, b in intervalos)))
    menor = min(s)
    piso = [menor]
    for _ in range(H):
        piso.append(2*piso[-1]//3)
    raices = {}
    for a, b in intervalos:
        for m in range(a, b+1):
            if m % 3 == 0:
                continue
            cuenta["minimos"] += 1
            z = m
            for i in range(H+1):
                if z < m or z < piso[H-i]:
                    break
                cuenta["sufijos"] += 1
                if z >= menor and alcanza(z, s, menor):
                    raices[m] = H-i
                    break
                z = (3*z+1)//2 if z % 2 else z//2
    cuenta["raices"] = len(raices)
    return raices


def origen(k, H, raices):
    x, y = 9*k-7, 81*k-61
    tope = [y]
    for _ in range(H):
        tope.append((3*tope[-1]+1)//2)
    nodos = 0

    def recorre(b, j, m):
        nonlocal nodos
        while m <= b <= tope[j]:
            nodos += 1
            if b <= y and (b % 81 == 20 or (b <= x and b % 9 == 2)):
                return b
            if not j:
                break
            if b % 9 in (2, 8):
                a = recorre((2*b-1)//3, j-1, m)
                if a:
                    return a
            j -= 1
            b *= 2
        return None

    for m, t in raices.items():
        valor = recorre(m, t, m)
        if valor:
            return nodos, (valor, m)
    return nodos, None


def calcular(k, H):
    if k < 1 or H < 0:
        raise ValueError("Se requieren k positivo y plazo no negativo")
    x, y = 9*k+2, 81*k+20
    p = ampliar(prefijo(x, H) | prefijo(y, H))
    s = semillas(p)
    cuenta = Counter(objetivo=len(p), semillas=len(s))
    raices = candidatos(k, H, s, cuenta)
    nodos, contacto = origen(k, H, raices)
    print("Ventanas", k, H, dict(cuenta), nodos, contacto, flush=True)
    return p, raices, contacto


def tabla(destino, cruce):
    lista = ((12253269, 42, 275), (64125013, 48, 321), (77363285, 60, 2603),
             (98236501, 63, 1569), (119863381, 54, 33), (132839509, 47, 95))
    filas = []
    series = []
    for b, d, u in lista:
        k = b+2**(d-1)*u
        H = 6*(k.bit_length()-1)//5
        p, raices, contacto = calcular(k, H)
        if contacto is not None:
            raise ValueError((k, H, contacto))
        filas.extend(f"{k} {m} {t}\n" for m, t in sorted(raices.items()))
        fila = dict(serie="minimos_ventanas", fecha="2026-12-16", indice=b, plazo=H,
                    total=len(raices), formula=sum(m in p for m in raices),
                    copa=sum(t == H for t in raices.values()),
                    ambas=sum(m in p and t == H for m, t in raices.items()))
        series.append(json.dumps(fila, separators=(",", ":"))+"\n")
    destino.write_text("".join(filas), encoding="ascii")
    cruce.write_text("".join(series), encoding="ascii")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    accion = parser.add_subparsers(dest="modo", required=True)
    caso = accion.add_parser("caso")
    caso.add_argument("indice", type=int)
    caso.add_argument("plazo", type=int)
    grupo = accion.add_parser("tabla")
    grupo.add_argument("salida", type=Path)
    grupo.add_argument("cruce", type=Path)
    args = parser.parse_args()
    if args.modo == "tabla":
        tabla(args.salida, args.cruce)
    else:
        calcular(args.indice, args.plazo)
