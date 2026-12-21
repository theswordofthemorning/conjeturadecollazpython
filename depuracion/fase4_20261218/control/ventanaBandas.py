"""Todas las bandas de una clase, por transporte y ventana del visitante."""
from argparse import ArgumentParser
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir
from intervaloVisita import salto, bloques

CAMPOS = 'padre nodo w nivel p d h M y'


def recorrer(x, z, w, j, u, k):
    """Testigo con menor peso efectivo, luego menor reloj y mayor entrada."""
    if 3**w < 2**j:
        return 0, 0, 0, 1, z
    if not 3**w > 2**j or not x or salto(x, j) != (z, w):
        raise ValueError('Se exige fecha positiva y prefijo correcto')
    P = w+u
    # Hacer el transporte con un tamaño universal, incluso para x pequeño.
    q = ((1 << j)+2*P+2)*3**w
    a = x+(q*3**u << j)
    b = z+q*3**P
    assert (3**w)*a <= b << j < (b+1) << j <= 3**w*(a+2**j+1)
    assert a > (3**P << j)*(2**j+1+2*P)
    tabla, saltos = bloques(k)
    m = 1 << k
    K = 1
    for p in range(1, P+1):
        K *= 3
        desde = max(p, (2*a*K//(3*(b+1))).bit_length())
        hasta = min(2*p-1, (((3*a-3+2*p-1)*K)//(3*b)).bit_length()-1)
        for d in range(desde, hasta+1):
            assert 3**w << d <= K << j
            lo = max((2*a+1)//3, (3*(b << d)-d*K+3*K-1)//(3*K))
            hi = min(a-1, (3*((b+1) << d)-1-K)//(3*K))
            while lo <= hi:
                if d >= k and hi >= m:
                    hi -= saltos[hi % m]
                else:
                    hi -= 1-hi % 2
                if hi < lo:
                    break
                y = hi
                hi -= 1
                y0 = y
                faltan, t = p, d
                while t >= k:
                    v, paso, i = tabla[y % m]
                    y = v+paso*(y >> k)
                    t -= k
                    faltan -= i
                    if y < a or faltan > t:
                        break
                else:
                    Y, i = salto(y, t)
                    h = i-faltan
                    if h < 0:
                        continue
                    M = 3**h*(b+1)-Y
                    if 1 <= M <= 2**h:
                        socio = y0-(q*3**(P-p) << d)
                        assert socio > 0 and salto(socio, d) == (3**h*(z+1)-M, p+h)
                        assert (3**w << d) < K << j or socio < x
                        return p, d, h, M, socio
    return None


def completar(x, z, w, j, u, nodo):
    palabra = bin(nodo)[3:]
    # Resolver simultáneamente la condición de toda la palabra añadida.
    num, peso = 0, 0
    for l, r in enumerate(map(int, palabra)):
        if r:
            num = 3*num+(1 << l)
            peso += 1
    m = 1 << len(palabra)
    q = (-(num+3**peso*z)*pow(3**(w+u+peso), -1, m)) % m
    a = x+(q*3**u << j)
    b = z+q*3**(w+u)
    for r in map(int, palabra):
        assert b % 2 == r
        b = (b*3**r+r)//2
    return a, b, w+peso, j+len(palabra)


def ejecutar(op):
    filas = []
    perfil = {v['padre']: v['finito'] for v in leer(op.perfil)}
    for f in leer(op.tabla):
        r, x, w, z = (f[c] for c in ('padre', 'origen', 'peso', 'destino'))
        nodos = [1]
        for n in nodos:
            a, b, W, J = completar(x, z, w, op.fecha, op.tritos+2, n)
            t = recorrer(a, b, W, J, op.tritos+2, op.bloque)
            k = op.tritos+1 if t is None else max(0, t[0]-W-2)
            filas.append((r, n, W, k, *([-1, -1, -1, -1, 0] if t is None else t)))
            if n == 1 and k < perfil[r]:
                nodos.extend(range(2, 2**(op.bits+1)))
    escribir(op.salida, CAMPOS, filas)
    print('Ventanas', len(filas))


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for c in ('tabla', 'perfil', 'salida'):
        p.add_argument('--'+c, type=Path, required=True)
    for c in ('fecha', 'tritos', 'bits', 'bloque'):
        p.add_argument('--'+c, type=int, required=True)
    ejecutar(p.parse_args())
