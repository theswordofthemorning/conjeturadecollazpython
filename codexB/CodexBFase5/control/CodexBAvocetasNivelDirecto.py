"""Segundo control del nivel único. Regenera una base en cada caso.

Se ejecuta aparte del barrido con ventanas. No cambia el origen de
los índices, no conserva pivotes de otro resto y comprueba 83 objetivos
por caso. Los límites son parte del certificado de nueve bits.
"""

import argparse


def peso(k, x):
    w = 0
    for _ in range(k):
        if x % 2 == 1:
            w += 1
            x = 3 * x + 1
        x //= 2
    return w


def banco():
    return sorted(
        ((k, v, 2 ** k * 3 ** v, [peso(k, x) for x in range(2 ** k)])
         for k in range(10) for v in range(6)
         if k + v >= 5 and 2 ** k * 3 ** v <= 4200), key=lambda t: t[2]
    )


def directo(d, z, palabras):
    """Cada bit j representa la respuesta en 3^w*j+y."""
    pivotes = {}
    for k, v, s, pesos in palabras:
        mascara = (1 << k) - 1
        patron = 1 + (1 << s) + (1 << (2 * s)) + (1 << (3 * s))
        for i in range(s):
            if pesos[(d * i + z) & mascara] != 5 - v:
                continue
            fila = patron << i
            while fila:
                p = fila.bit_length() - 1
                if p in pivotes:
                    fila ^= pivotes[p]
                else:
                    pivotes[p] = fila
                    break
    n = 0
    for salto, tope, resto in ((8, 24, 0), (4, 320, 3)):
        for i in range(tope):
            if (d * i + z) % salto != resto:
                continue
            n += 1
            fila = (1 << i) + (1 << (i + salto))
            while fila:
                p = fila.bit_length() - 1
                if p not in pivotes:
                    raise ValueError((d, z, salto, i, p))
                fila ^= pivotes[p]
    if n != 83:
        raise ValueError((d, z, n))
    return len(pivotes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clase", type=int, choices=(1, 3), help="limita D módulo 8")
    parser.add_argument("--caso", type=int, nargs=2, metavar=("D", "Z"))
    opciones = parser.parse_args()
    palabras = banco()
    if opciones.caso:
        d, z = opciones.caso
        if not (0 <= d < 512 and d % 8 in (1, 3) and 0 <= z < 512):
            parser.error("se requieren d y z entre 0 y 511, d módulo 8 en {1,3}")
        print(d, z, directo(d, z, palabras), 83)
        return
    print("Control directo. Un sistema por par de residuos módulo 512 y 83 igualdades por sistema.")
    print("D_mod_8 casos objetivos rango_mínimo rango_máximo suma_de_rangos")
    for clase in (1, 3):
        if opciones.clase and clase != opciones.clase:
            continue
        rangos = []
        for d in range(clase, 512, 8):
            rangos.extend(directo(d, z, palabras) for z in range(512))
        print(clase, len(rangos), 83 * len(rangos), min(rangos), max(rangos), sum(rangos),
              flush=True)


if __name__ == "__main__":
    main()
