"""Construct and verify a witness for Theorem 5. Only standard Python is needed."""
from argparse import ArgumentParser
from pathlib import Path

MODULO = 589_824


def paso(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def cuatro(y):
    for a in range(1, 5):
        z, resto = divmod((y << a) - 1, 3)
        if resto == 0 and z % 3:
            return z << (4 - a), 4 - a
    raise ArithmeticError("No four-step inverse")


def dos_posiciones(d, k, y, b):
    modulo = 3 ** (k + 2)
    meta = (pow(2, d, modulo) * y - 9 * b) % modulo
    potencias = {}
    valor = 1
    # All pairs of the covering certificate lie in the first 238961 positions.
    for j in range(min(d, 238_961)):
        i = potencias.get((meta - valor) % modulo)
        if i is not None:
            return i, j
        potencias[(3 * valor) % modulo] = j
        valor = (2 * valor) % modulo
    raise ArithmeticError("No pair found")


def verificar(x, r, y, d, posiciones):
    if x <= 0 or x % MODULO != r or len(posiciones) != 18:
        raise ArithmeticError("Invalid start or weight")
    fecha = 0
    for i in posiciones:
        if not fecha <= i < d:
            raise ArithmeticError("Invalid position")
        x, resto = divmod(x, 1 << (i - fecha))
        if resto or x % 2 == 0:
            raise ArithmeticError("Incorrect parities")
        x = paso(x)
        fecha = i + 1
    if x != y << (d - fecha):
        raise ArithmeticError("Incorrect target")


def construir(r, y, d=238_977):
    if not (0 <= r < MODULO and y > 0 and y % 3 and d >= 238_977):
        raise ValueError("Need 0 <= r < 589824, y > 0 coprime to 3, d >= 238977")
    b = r
    primeras = []
    for i in range(16):
        if b % 2:
            primeras.append(i)
        b = paso(b)
    p = len(primeras)
    destino = y
    ultimas = []
    for n in range(1, 17 - p):
        destino, impar = cuatro(destino)
        ultimas.append(d - 4 * n + impar)
    largo = d - 16 - 4 * (16 - p)
    k = 2 + p
    i, j = dos_posiciones(largo, k, destino, b)
    t, resto = divmod((destino << largo) - 3 * (1 << i) - (1 << j) - 9 * b, 3 ** (k + 2))
    if resto or t < 0:
        raise ArithmeticError("Invalid progression index")
    x = r + MODULO * t
    posiciones = primeras + [16 + i, 16 + j] + list(reversed(ultimas))
    verificar(x, r, y, d, posiciones)
    return x, posiciones


if __name__ == '__main__':
    opciones = ArgumentParser(description=__doc__)
    opciones.add_argument('residue', type=int)
    opciones.add_argument('target', type=int)
    opciones.add_argument('--steps', type=int, default=238_977)
    opciones.add_argument('--output', type=Path, help='New file for the origin in hexadecimal')
    args = opciones.parse_args()
    origen, impares = construir(args.residue, args.target, args.steps)
    print(f'checked: residue={args.residue} target={args.target} steps={args.steps}')
    print('origin bits:', origen.bit_length())
    print('odd positions:', *impares)
    if args.output:
        with args.output.open('x', encoding='ascii') as salida:
            salida.write(hex(origen) + '\n')
