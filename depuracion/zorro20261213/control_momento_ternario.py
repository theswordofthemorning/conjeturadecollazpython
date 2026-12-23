"""Verificar la compensación cuadrática y la cota para la constante ternaria."""
import argparse
from collections import defaultdict
from fractions import Fraction as Q

from control_compensa_ternaria import cilindros, inverso
from control_regreso_total import exigir

COEF = (Q(5, 32), Q(109, 64), Q(2193, 17920), -Q(23, 480))


def F(x):
    return sum(a*x**i for i, a in enumerate(COEF, 1))


def paso(k, s):
    return 1+(1-4*k)*s/5-4*(4*k*k-2*k)*s*s/15


def log_superior(x, n):
    z = (x-1)/(x+1)
    exigir(0 <= z < 1, x)
    return 2*(sum(z**(2*i+1)/(2*i+1) for i in range(n))
              +z**(2*n+1)/((2*n+1)*(1-z*z)))


def constante():
    u = Q(3, 2)
    for d in range(3):
        inferior, superior = Q(1, 2**d), u/2**d
        extremos = (inferior, superior)
        exigir(min(paso(d, s) for s in extremos) > 0, d)
        exigir(max(paso(d+1, s) for s in extremos) < 0, d)
        # La salida histórica muestra el último sumando en el extremo superior.
        print('d', d, 'último incluido', paso(d, superior), 'primero excluido', paso(d+1, inferior))
    for x in map(Q, range(5)):
        tres = sum(x*x/4**d*sum(paso(k, x/2**d) for k in range(d+1)) for d in range(3))
        cola = Q(5, 32)*x+x*x/64+Q(9, 35)*x**3/512
        exigir(F(x) == tres+cola, x)
    exigir(3*COEF[2]+4*COEF[3]*u > 0, COEF)
    probabilidades = []
    for y in range(27):
        z = y
        corto = z % 3 == 2
        z = 2*y
        largo = True
        for _ in range(3):
            if z % 3 != 2:
                largo = False
                break
            z = (2*z-1)//3
        exigir(not (corto and largo), y)
        if corto or largo:
            probabilidades.append(y)
    exigir(len(probabilidades) == 10, probabilidades)
    print('continuaciones en', probabilidades)
    momentos = (Q(4, 3), 1+2*log_superior(u, 6), Q(5, 2), Q(7, 2))
    I = sum(a*b for a, b in zip(COEF, momentos))
    B = (27*I-10*F(u))/17
    exigir(0 < B and Q(3382188, 10**7)*B < 1, B)
    print('F(3/2)', F(u), 'I superior', I, 'c inferior', 1/B)


def revisar(H, K):
    cortes = cilindros(H, K)
    pendientes = [(1, 0, 1, 0)]
    momentos = [0, 0, 0]
    fuera = 0
    sumas = defaultdict(int)
    denominador = 16**H
    u, v = K.numerator, K.denominator
    while pendientes:
        a, q, l, j = pendientes.pop()
        clave = (a, q*inverso(l, a) % a) if q % 2 else None
        if clave not in cortes and j < H:
            pendientes.append((a, 2*q, 2*l, j+1))
            pendientes.append((3*a, 2*q+a, 2*l, j+1))
            continue
        d = q+l-a
        peso = a*16**(H-j)
        momentos[0] += peso*l*l
        momentos[1] += peso*l*(a-2*d)
        momentos[2] += peso*d*(d-a)
        exigir(d >= 0 and 2*a*v <= 3*u*l, (a, q, l))
        if clave in cortes:
            sumas[clave] += peso*(15*u*u*l*l+3*u*v*l*(a-2*d)-4*v*v*d*(d-a))
        else:
            exigir(a*v <= u*l, (a, q, l))
            fuera += peso*l*l
    exigir(momentos == [denominador, denominador, 0], momentos)
    total = 0
    for (a, y), l in cortes.items():
        cota = K*K*F(Q(a, l)/K)/a
        valor = Q(sumas[a, y], 15*u*u*denominador)
        exigir(valor <= cota, (H, K, a, y, valor, cota))
        total += valor
    exigir(total >= 1+1/(5*K)-Q(6*fuera, 5*denominador), (H, K))
    print(H, K, len(cortes), momentos[2], total)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--alturas', type=int, nargs='+', required=True)
    p.add_argument('--umbrales', type=Q, nargs='+', required=True)
    a = p.parse_args()
    exigir(min(a.alturas) >= 0 and min(a.umbrales) >= 1, vars(a))
    constante()
    print('H K clases momento_cuadrático contribución_de_éxitos')
    for H in a.alturas:
        for K in a.umbrales:
            revisar(H, K)


if __name__ == '__main__':
    main()
