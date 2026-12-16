"""Contraste por un centro racional y preimágenes sin piso."""
import argparse
import json
from fractions import Fraction
from pathlib import Path
import subprocess

from control_quince_doble import exigir, huella, t, valores


def centro(x, a, radio):
    for e in range(-1, 60):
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
    L = 132
    exigir(3**(L+H+1)*(y+1) < 4**(L+1)*2**H*(min(semillas)-1), "longitud")
    for e in range(-1-H-L, 59+L+1):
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


def limites(intervalos):
    # Se suman entradas y salidas, conservando cubiertos los dos extremos.
    variacion = {}
    for a, b in intervalos:
        variacion[a] = variacion.get(a, 0)+1
        variacion[b+1] = variacion.get(b+1, 0)-1
    dentro = 0
    for z in sorted(variacion):
        if not dentro:
            inicio = z
        dentro += variacion[z]
        if not dentro:
            yield inicio, z-1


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
    return p, raices


def anterior(ejecutable, k, H, raices):
    texto = f"{k} {H} {len(raices)}\n"+"".join(f"{m} {j}\n" for m, j in raices.items())
    resultado = subprocess.check_output([ejecutable], input=texto, text=True)
    return tuple(map(int, resultado.split()))


def validar(ejecutable, certificado, cruce):
    # Entradas independientes de las expresiones b+2^(d-1)*u de la tabla.
    casos = ((604731407530069, 58, 5), (45176733826185301, 66, 5),
             (1500527338245888702549, 84, 9), (7235735362912669857877, 86, 5),
             (297237575526316117, 69, 6), (6685030829717589, 62, 5))
    datos = [tuple(map(int, f.split())) for f in certificado.read_text().splitlines()]
    conteos = [json.loads(f) for f in cruce.read_text().splitlines()]
    exigir(len(conteos) == len(casos), "número de bases")
    reconstruidos = []
    for (k, H, radio), fila in zip(casos, conteos):
        exigir(k.bit_length()-1 >= 20 and (k.bit_length()-1)*6//5 == H, k)
        p, raices = contraste(k, H, radio)
        reconstruidos.extend((k, m, t) for m, t in sorted(raices.items()))
        propios = set(raices) & p
        inmediatos = {m for m in raices if H == raices[m]}
        exigir(fila == dict(serie="minimos_ventanas", fecha="2026-12-16",
                             indice=k % 2**27, plazo=H, total=len(raices), formula=len(propios),
                             copa=len(inmediatos), ambas=len(propios & inmediatos)), fila)
        retiro = anterior(ejecutable, k, H, raices)
        exigir(retiro[-1] == 0, retiro)
        print("Sin piso", *retiro, flush=True)
    exigir(datos == reconstruidos, "discrepan los mínimos o sus plazos")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ejecutable", type=Path)
    parser.add_argument("certificado", type=Path)
    parser.add_argument("cruce", type=Path)
    args = parser.parse_args()
    validar(args.ejecutable.resolve(), args.certificado, args.cruce)
