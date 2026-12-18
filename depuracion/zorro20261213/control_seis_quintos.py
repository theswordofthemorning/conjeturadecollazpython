"""Palabras, índices y trayectorias para la demora a seis quintos."""
import argparse
from fractions import Fraction
from hashlib import sha256
from random import Random
from pathlib import Path

from control_regreso_total import exigir, paso
from control_separacion_cierre import minimo


class HojaPequena(ArithmeticError):
    def __init__(self, p, fecha, hoja):
        super().__init__(p.bit_length()-1, fecha, hoja.bit_length())
        self.indice = p
        self.fecha = fecha
        self.hoja = hoja


def v3(x):
    n = 0
    while x % 3 == 0:
        x //= 3
        n += 1
    return n


def prefijo(bits):
    w, a = 0, 0
    for i, bit in enumerate(bits):
        if bit:
            a = 3*a+2**i
            w += 1
    return w, a


def verificar_palabra(bits, ajuste=False):
    l = len(bits)
    m = l//100 if ajuste else l//20
    exigir(bits[0] == 0 and bits[-4:] == [1, 1, 0, 0], l)
    w = 0
    for i, bit in enumerate(bits, 1):
        w += bit
        exigir(500*abs(2*w-i) <= l, (i, w, l))
    _, a = prefijo(bits)
    exigir(a <= 2**(l+24), l)
    return (w, a) if ventanas(bits, m, ajuste) else None


def ventanas(bits, m, ajuste):
    l = len(bits)
    # Recurrencia de la ventana deslizante, retirando la primera cifra.
    v, b = prefijo(bits[:m])
    for i in range(l-m+1):
        if (ajuste and 4*v < m) or (4*b+2**m) % 3**v == 0:
            return False
        if i == l-m:
            break
        if bits[i]:
            v -= 1
            b -= 3**v
        exigir(b % 2 == 0, (i, v))
        b //= 2
        if bits[i+m]:
            v += 1
            b = 3*b+2**(m-1)
    return True


def clases(h, c, modulo=1, residuo=0, coste=0, ajuste=False):
    exigir(0 < modulo <= 2**coste and modulo % 2 == 1, modulo)
    C = h//5+c+coste
    b = (C+999)//1000
    L = C+b
    l = L-28
    J = (171*L+49)//50 if ajuste else (7*L+1)//2
    k = J+l
    R = h-coste-2-k
    exigir(l >= 3000 and R > 0 and b >= 4, (l, R, b))
    bajo = 2**(h+1)-modulo*2**(h-coste)
    par = 2**(R+2)
    p0 = bajo+((2**R*pow(3, 1-R, 4)-21)*pow(81, -1, par)-bajo) % par
    p0 += par*((residuo-p0)*pow(par, -1, modulo) % modulo)
    exigir(p0 % modulo == residuo and bajo <= p0 < bajo+par*modulo, p0.bit_length())
    u = (81*p0+21)//2**R
    z = (3**(R+1)*u-1)//4
    exigir(p0 % 8 == 3 and z % 27 == 20 and v3(z+1) == 1, h)
    return C, b, L, l, J, k, R, p0, z


def posicion(L, J, w, k, R, extremo, modulo=1):
    D, M = 2**L, 2**(k+L)
    tope = D//16
    for i in range(J+1):
        j = i if extremo == 0 else J-i
        z = (pow(3, -R-5-w-j, M)*pow(modulo, -1, M)*2**j) % M
        distancia = minimo(z, M, tope)
        if distancia*D > 2*M:
            x = Fraction(z, M)
            mejor = x.limit_denominator(tope)
            exigir(abs(x-mejor)*mejor.denominator*D > 2, j)
            return j
    raise ArithmeticError('separación')


def mirar(p, R, bits, H, b, extra):
    x = 81*p+20
    y = x
    for _ in range(R):
        exigir(y % 2 == 1, p.bit_length())
        y = paso(y)
    exigir(y == 3**R*((x+1)//2**R)-1 and y % 4 == 2, R)
    y = paso(paso(y))
    exigir(y % 27 == 20, R)
    s = ((4*y+1)//3**(R+2))*2**(R+1)-1
    exigir(s == 54*p+13, R)
    cantidad, minimo = 0, None
    for bit in bits:
        exigir(y % 2 == bit, (R, len(bits)))
        y = paso(y)
    # Se vuelve al principio del tramo para comprobar todas las visitas
    # por el exponente ternario de la fuente y, por separado, por R.
    fin = y
    y = (3**(R+1)*((x+1)//2**R)-1)//4
    for j in range(R+3, H+b+1):
        y = paso(y)
        if j == R+2+len(bits):
            exigir(fin == y, j)
        if j == H+extra:
            exigir(y % 16 == 11, (H, extra))
        if y % 27 != 20:
            continue
        cantidad += 1
        r = v3(4*y+1)-1
        t = ((4*y+1)//3**(r+1))*2**r-1
        hoja = 16*(y//27)+11
        while hoja % 3 == 2:
            hoja = (2*hoja-1)//3
        exigir(t == hoja, (j, r))
        if t < 54*p+13:
            raise HojaPequena(p, j, t)
        margen = t.bit_length()-p.bit_length()
        minimo = margen if minimo is None else min(minimo, margen)
    return cantidad, minimo


def ensayo(h, c, semilla, intentos, archivo, modulo=1, residuo=0, coste=0, ajuste=False):
    C, b, L, l, J, k, R, p0, z = clases(h, c, modulo, residuo, coste, ajuste)
    rng = Random(semilla)
    d = modulo*3**(R+5)
    m = 2**k
    inv = pow(d, -1, m)
    W = (l-4)//2+2
    f = 3**(W+J)
    retro = pow(f, -1, m)
    for extremo in (0, 1):
        j = posicion(L, J, W, k, R, extremo, modulo)
        v = J-j
        vistos = set()
        primer = None
        for i in range(1, intentos+1):
            centro = [0, 1]
            for _ in range((l-6)//2):
                q = rng.getrandbits(1)
                centro.extend((q, 1-q))
            if l % 2:
                centro.append(0)
            centro += [1, 1, 0, 0]
            res = verificar_palabra(centro, ajuste)
            if res is None:
                continue
            w, A = res
            exigir(w == W, (W, w))
            total = (3**j-2**j)*3**(w+v)+2**j*A*3**v+2**(j+l)*(3**v-2**v)
            a = ((-retro*total-z)*inv) % m
            X, resto = divmod(f*(z+d*a)+total, m)
            exigir(not resto and X % 2**L not in vistos, i)
            vistos.add(X % 2**L)
            y = X % 2**L
            for _ in range(C):
                y = paso(y)
            if i == 1:
                primer = y % 16
            aceptado = False
            for extra in range(0, b-3, 4):
                if y % 16 == 11:
                    p = p0+modulo*2**(R+2)*a
                    exigir(p.bit_length() == h+1 and p%8 == 3, h)
                    if ajuste:
                        cola = []
                        imagen = X
                        for _ in range(L):
                            cola.append(imagen % 2)
                            imagen = paso(imagen)
                        if not ventanas(cola, l//100, True):
                            break
                    n, margen = mirar(p, R, [1]*j+centro+[1]*v, h+C-coste, b, extra)
                    aceptado = True
                    print(h, c, j, v, extra, hex(p), file=archivo, flush=True)
                    print('origen', h, c, C, b, l, R, j, v, i, primer, extra, n, margen,
                          sha256(hex(p).encode()).hexdigest(), flush=True)
                    break
                for _ in range(4):
                    y = paso(y)
            if aceptado:
                break
        else:
            raise ArithmeticError((h, extremo, intentos))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--alturas', nargs='+', type=int, required=True)
    parser.add_argument('--adicionales', nargs='+', type=int, required=True)
    parser.add_argument('--semilla', type=int, required=True)
    parser.add_argument('--intentos', type=int, required=True)
    parser.add_argument('--origenes', type=Path, required=True)
    args = parser.parse_args()
    exigir(min(args.adicionales) >= 0 and args.intentos > 0, args)
    with args.origenes.open("w") as archivo:
        for h in args.alturas:
            for c in args.adicionales:
                ensayo(h, c, args.semilla, args.intentos, archivo)
