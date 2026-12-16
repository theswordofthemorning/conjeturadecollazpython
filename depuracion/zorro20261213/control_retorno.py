"""Centro racional, clases de índices y bloques de diez paridades."""
import argparse
import json
from fractions import Fraction
from pathlib import Path

from control_quince_doble import exigir, huella, t, valores
from control_ventanas import limites


def centro(x, a, radio):
    for e in range(-1, 118):
        p = Fraction(3)**e
        cociente = x*p/a
        j = cociente.numerator.bit_length()-cociente.denominator.bit_length()
        f = Fraction(2)**j/p
        if x-radio <= (a-1)*f and (a+1)*f <= x+radio:
            return e, j
    raise ValueError(("falta un centro", x, a))


def cubrir(x, y, H, semillas, radio):
    # La relajación incluye todos los terminales impares 2a+1.
    for a in semillas:
        centro(x, a, radio)
    exigir(3**H*H < (min(semillas)-1)*2**H, "altura del mínimo")
    L = 270
    exigir(3**(L+H+1)*(y+1) < 4**(L+1)*2**H*(min(semillas)-1), "longitud")
    for e in range(-1-H-L, 117+L+1):
        factor = Fraction(3)**e
        # Todos los exponentes binarios posibles, sin una cota previa.
        while (x-radio)*factor <= y+H:
            factor *= 2
        while (x-radio)*factor > y+H:
            factor /= 2
        while (x+radio)*factor >= 1:
            bajo = max(1, -(-(x-radio)*factor // 1)-H)
            alto = min(y, (x+radio)*factor // 1)
            if alto >= bajo:
                yield bajo, alto
            factor /= 2


def contraste(k, H, radio):
    x, y = valores(k)
    p = huella(x, H) | huella(y, H)
    s = p | {a//2 for a in p if a % 2} | {(2*a-1)//3 for a in p if a % 3 == 2}
    intervalos = list(limites(cubrir(x, y-81, H, s, radio)))
    enteros = sum(b-a+1 for a, b in intervalos)
    raices = {}
    intentos = 0
    inferior = min(p)
    for a, b in intervalos:
        for m in range(a, b+1):
            if not m % 3:
                continue
            z = m
            for j in range(H+1):
                if z < m:
                    break
                if 2*z+1 >= inferior and not huella(z, 0).isdisjoint(p):
                    raices[m] = H-j
                    break
                z = t(z)
            intentos += 1
    print("Centro", k, H, len(p), len(s), len(intervalos), enteros, intentos, len(raices))
    return raices


def bloque(a, longitud):
    p = 0
    for _ in range(longitud):
        p += a % 2
        a = t(a)
    return a, p


def saltos(a, j, tabla):
    peso = 0
    for _ in range(j//10):
        q, r = divmod(a, 1024)
        c, e = tabla[r]
        a = c+3**e*q
        peso += e
    b, e = bloque(a, j % 10)
    return b, peso+e


def revisar(k, H, raices):
    tabla = [bloque(a, 10) for a in range(1024)]
    contactos = []
    total = ajustados = 0
    for m, J in raices.items():
        exigir(m > J, (m, J))
        for p in range(J+1):
            v = 3**p
            for j in range((v-1).bit_length(), J+1):
                umbral = (3*m-j)*2**j
                if umbral > 3*v*(81*k-61):
                    break
                for d, e in ((81, 20), (9, 2)):
                    l = min(k-1, (m*2**j-e*v)//(d*v))
                    while l >= 0:
                        a = d*l+e
                        if a < m or 3*v*a < umbral:
                            break
                        total += 1
                        ajustados += 3*v*a >= (3*m-p)*2**j
                        # Se prueba incluso lo descartado por el ajuste de peso.
                        if saltos(a, j, tabla) == (m, p):
                            z = a
                            for _ in range(j):
                                if z < m:
                                    break
                                z = t(z)
                            if z == m:
                                exigir(not huella(a, j+H-J).isdisjoint(
                                    huella(9*k+2, H) | huella(81*k+20, H)), (a, m))
                                contactos.append((j+H-J, m, H-J, d, l, j, p))
                        l -= 1
    return total, ajustados, sorted(contactos)


def comprobar(salida, origenes, cruce):
    casos = ((495, 168439771625864539414370431283456672200789, 163, 7),
             (603, 205190267253325893468414888886087639038037, 167, None),
             (851, 289580294249718632407331791529166155479125, 184, None),
             (885, 301149894725030540165086528181846274668629, 164, 49))
    lista, visitas, filas = [], [], []
    for u, k, H, menor in casos:
        exigir(k == 604731407530069+2**128*u, k)
        raices = contraste(k, H, 7)
        n, a, contactos = revisar(k, H, raices)
        exigir((contactos[0][0] if contactos else None) == menor, (u, contactos))
        lista.extend((u, m, H-t) for m, t in sorted(raices.items()))
        visitas.extend((u,)+fila for fila in contactos)
        filas.append(dict(serie="banda_retorno", fecha="2026-12-16", indice=u, plazo=H,
                          total=n, formula=a, copa=len(contactos), ambas=len(contactos)))
        print("Clases", u, n, a, len(contactos), menor, flush=True)
    for ruta, datos in ((salida, lista), (origenes, visitas)):
        leidos = [tuple(map(int, f.split())) for f in ruta.read_text().splitlines()]
        exigir(leidos == datos, ruta)
    exigir([json.loads(f) for f in cruce.read_text().splitlines()] == filas, cruce)
    print("Coinciden", len(lista), len(visitas), len(filas))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("minimos", type=Path)
    parser.add_argument("origenes", type=Path)
    parser.add_argument("cruce", type=Path)
    args = parser.parse_args()
    comprobar(args.minimos, args.origenes, args.cruce)
