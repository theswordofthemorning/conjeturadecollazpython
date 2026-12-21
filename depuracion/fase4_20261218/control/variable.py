"""Proporción de LeyMayoritaria con P=3 y cuota dependiente del origen."""
from argparse import ArgumentParser
from fractions import Fraction
from math import isqrt


def retroceder(m, b, H, J, cuota):
    # Parámetro original t, sin invertir 2 módulo una potencia de tres.
    # Todos los nodos mantienen t=a+M*i e y_anterior=u+v*i.
    y, c = m, 3**b << H
    rangos = []
    for h in range(H+1):
        if y > 1:
            pila = [(0, 1, 0, 1, y, c)]
            while pila:
                d, f, a, M, u, v = pila.pop()
                if d and cuota*f >= (3*y << d) and (f>1 or cuota > (3*y << d)):
                    assert 3*u*y < cuota*(y+c*a)
                    assert 3*v*y <= cuota*c*M
                    assert 0 < u < m+(3**b << H)*a
                    rangos.append((h, d, M, a))
                    continue
                if d == J or cuota*f*3**(J-d) < (3*y << J):
                    continue
                pila.append((d+1, f, a, M, u*2, v*2))
                if v % 3:
                    j = (2-u)*v % 3
                    pila.append((d+1, 3*f, a+M*j, M*3, (2*(u+v*j)-1)//3, 2*v))
                elif u % 3 == 2:
                    pila.append((d+1, 3*f, a, M, (2*u-1)//3, 2*v//3))
        if y % 2:
            y, c = 3*y+1, c*3
        y, c = y//2, c//2
    return rangos


def avanzar(m, b, H, J, cuota):
    # Los c_d de todas las palabras directas de longitud d satisfacen
    # 2^d T^d(x)=3^w x+c_d sobre el único residuo correspondiente.
    objetivos = []
    potencia = 3**b
    y = m
    for h in range(H+1):
        if y >= 2:
            objetivos.append((h, y, potencia, H-h))
        if y & 1:
            potencia *= 3
            y = (3*y+1)//2
        else:
            y //= 2
    rangos = []
    pila = [(0, 1, 0)]
    inversas = {}
    while pila:
        d, f, c = pila.pop()
        if d:
            for h, y, k, j in objetivos:
                precio = 3*y*2**d
                if cuota*f < precio or (c == 0 and cuota*f == precio):
                    continue
                # Se despeja 2^(d+j)*k*t = c-2^d*y módulo f.
                g = min(k, f)
                z = c-2**d*y
                if z % g:
                    continue
                M = f//g
                llave = (M, d+j)
                if llave not in inversas:
                    inversas[llave] = pow(2**(d+j), -1, M)
                a = z//g * inversas[llave] % M
                rangos.append((h, d, M, a))
        if d < J:
            pila.append((d+1, f, c))
            pila.append((d+1, 3*f, 3*c+2**d))
    return rangos


def comparar(rangos, J):
    cubiertas = set()
    f = Fraction()
    for M, a in sorted({(M, a) for _, _, M, a in rangos}):
        assert 0 <= a < M and 3**J % M == 0
        z = M//3
        while z and (z, a%z) not in cubiertas:
            z //= 3
        if z == 0:
            cubiertas.add((M, a))
            f += Fraction(1, M)
    assert 0 <= f <= 1
    return f, min((M for M, _ in cubiertas), default=0)


def intervalos(rangos, J):
    # Leer las cifras ternarias al revés. Dos cilindros disjuntos
    # producen dos intervalos disjuntos de enteros en [0,3^J).
    datos = []
    for _, _, M, a in rangos:
        i = 0
        z = M
        while z > 1:
            i = 3*i+a%3
            a //= 3
            z //= 3
        longitud = 3**J//M
        datos.append((i*longitud, (i+1)*longitud))
    ultimo = cantidad = 0
    for l, r in sorted(datos):
        cantidad += max(0, r-max(l, ultimo))
        ultimo = max(ultimo, r)
    return Fraction(cantidad, 3**J), min((i[2] for i in rangos), default=0)


def presentar(op):
    m, b = op.origen, op.exponente
    cuota = isqrt(18*((m-1)//2))
    H, J = max(op.fechas), max(op.relojes)
    if op.metodo == "directo":
        rangos = avanzar(m, b, H, J, cuota)
        contar = intervalos
    else:
        rangos = retroceder(m, b, H, J, cuota)
        contar = comparar
    print("m,B,H,J,cuota,p_num,p_den,menor_modulo,total_aciertos")
    for h in op.fechas:
        for j in op.relojes:
            # Para h<H, t se reescala por una potencia de dos invertible.
            sub = [i for i in rangos if i[0] <= h and i[1] <= j]
            f, modulo = contar(sub, j)
            print(m, b, h, j, cuota, f.numerator, f.denominator, modulo,
                  3**j*f.numerator//f.denominator, sep=",")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--origen", type=int, required=True)
    p.add_argument("--exponente", type=int, required=True)
    p.add_argument("--fechas", type=int, nargs="+", required=True)
    p.add_argument("--relojes", type=int, nargs="+", required=True)
    p.add_argument("--metodo", choices=("directo", "inverso"), required=True)
    opciones = p.parse_args()
    assert opciones.origen >= 3 and opciones.exponente >= 1
    assert min(opciones.fechas) >= 0 and min(opciones.relojes) >= 1
    presentar(opciones)
