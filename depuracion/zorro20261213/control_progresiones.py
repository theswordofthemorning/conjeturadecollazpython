"""Ensayo exacto de los prefijos y las congruencias en ventanas prescritas."""
import argparse
from collections import deque
from fractions import Fraction

from control_regreso_total import exigir, paso


def plantilla(b, d):
    cola = deque([(b, 0)])
    while cola:
        x, n = cola.popleft()
        if x % d == 0:
            a = x
            for _ in range(n):
                a = paso(a)
            exigir(a == b and x % 3, (b, d))
            return x, n
        if n < 30:
            cola.append((2*x, n+1))
            if x % 9 in (2, 8):
                cola.append(((2*x-1)//3, n+1))
    raise ArithmeticError((b, d))


def enviar(a, d):
    cola = deque([(a % d, "")])
    vistos = set()
    while cola:
        x, prefijo = cola.popleft()
        if not x:
            return prefijo
        if x not in vistos:
            vistos.add(x)
            cola.append((x*pow(2, -1, d) % d, prefijo+"0"))
            cola.append(((3*x+1)*pow(4, -1, d) % d, prefijo+"10"))
    raise ArithmeticError((a, d))


def logaritmo(x, m):
    j, periodo, modulo = int(x % 3 == 2), 2, 3
    for _ in range(1, m):
        modulo *= 3
        j, = [v for v in range(j, 3*periodo, periodo) if (pow(2, v, modulo)-x) % modulo == 0]
        periodo *= 3
    exigir(0 <= j < periodo and (pow(2, j, modulo)-x) % modulo == 0, (x, m))
    return j


def ensayo(b, n, m, d, A, razon, tope):
    z, longitud = plantilla(b, d)
    a = A
    palabra = ""
    for _ in range(n):
        palabra += str(a % 2)
        a = paso(a)
    palabra += enviar(a, d)
    J = 1
    while (4**J-3**J) % d:
        J += 1
    B = 4**J-3**J
    # La escala será X = (3b+1) 2^E. Se compara primero sin el factor 2^E.
    X = 3*b+1
    for _ in range(200):
        p = palabra.count("1")
        k = 0
        u = Fraction(z, 3**(p+J)*X)
        while u <= (razon+3)/4:
            u *= 2
            k += 1
        while u > (3*razon+1)/4:
            u /= 2
            k -= 1
        if (razon+3)/4 < u <= (3*razon+1)/4:
            break
        palabra += "10"*J
    else:
        raise ArithmeticError("rotacion")
    C = 0
    for i, bit in enumerate(palabra):
        if bit == "1":
            C = 3*C+2**i
    t = len(palabra)
    modulo = 3**(p+J+m)
    periodo = 2*(modulo//3)
    q = periodo+t+2*J+max(0, k)+32
    E = q-k
    ajuste = (pow(2, q, modulo)*z-3**J*C-3**(p+J)*A)*pow(B*2**t, -1, modulo)
    j = logaritmo(ajuste, p+J+m)
    i = q-t-j-2*J
    exigir(i >= 0 and (3**p*A+C) % d == 0, (A, b))
    if q > tope:
        return False, q, longitud
    y, resto = divmod((z << q)-(B << (t+j))-3**J*C, 3**(p+J))
    exigir(resto == 0 and (y-A) % (2**n*3**m*d) == 0, (y, A))
    exigir(X << E < y < razon*(X << E), (y, E))
    a = y
    for bit in palabra+"0"*j+"10"*J+"0"*i:
        exigir(a % 2 == int(bit), (b, n, m, d, A))
        a = paso(a)
    exigir(a == z, (a, z))
    return True, q, longitud


def controlar(tope):
    for n, m, d, razon in [(3, 2, 1, Fraction(4, 3)), (2, 1, 5, Fraction(3, 2)),
                            (1, 2, 7, Fraction(7, 4)), (0, 0, 13, Fraction(21, 10)),
                            (3, 0, 1, Fraction(11, 10))]:
        pruebas = [ensayo(b, n, m, d, A, razon, tope)
                   for A in range(2**n*3**m*d) for b in (1, 2, 5, 8, 11, 23, 101)]
        completos = [q for valido, q, _ in pruebas if valido]
        print(n, m, d, razon, len(pruebas), len(completos), max(completos, default=0),
              max(l for _, _, l in pruebas))


if __name__ == "__main__":
    analizador = argparse.ArgumentParser()
    analizador.add_argument("tope", type=int)
    controlar(analizador.parse_args().tope)
