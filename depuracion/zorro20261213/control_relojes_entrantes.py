"""Comprobar por inversión y por paridades alineadas el primer cruce de pendiente."""
import argparse
from collections import Counter
from fractions import Fraction

from control_regreso_total import exigir, factor, paso


def traza(a, pasos):
    valores, pesos = [a], [0]
    for _ in range(pasos):
        pesos.append(pesos[-1]+a%2)
        a = paso(a)
        valores.append(a)
    return valores, pesos


def negativo(M, r):
    e = 0
    for _ in range(r):
        e += int(M%2 == 0)
        M = M//2 if M%2 == 0 else (3*M-1)//2
    return e, M


def escala(x, z, i, v):
    l = Fraction(3**v, 2**i)
    return l, (z+1)/l-x-1


def clasificar(X, U, R, A, i, J):
    x = X[0]
    V, w = traza(A, J)
    exigir(V[-1] == X[i], (A, J))
    lam, m = escala(x, X[i], i, U[i])
    K = 0
    while 5*lam > 6:
        K += 1
        exigir(K<=J, (A, J))
        lam *= Fraction(2, 3) if V[J-K]%2 else 2
    exigir(4 < 5*lam <= 6, lam)
    d = K-i
    B = V[J-K]
    _, t = escala(B, X[i], K, w[J]-w[J-K])
    exigir(B+1 == lam*(x+1+m)-t and 0<=t<=2*K, (i, J))
    datos = (x, A, i, J, d)
    if d>=0:
        q = w[J]-w[J-K]-U[i]
        g = U[i]-w[J]+w[J-i]
        exigir(q>=0 and g>=0 and w[J-i]-w[J-K]==q+g, datos)
        exigir((not d and not g) or (d>0 and g>0), datos)
        M = 3**g*(x+1)-V[J-i]
        exigir(abs(M) <= 4*len(X)*3**g, datos)
        datos += (g, M)
        if 1 <= M <= 2**g:
            return 'proyección en 20', datos
        if M<=0:
            exigir(3**g*m>=1, datos)
            return 'corrección no positiva', datos
        r = R
        j = -g
    else:
        a = -d
        b = U[i]-w[J]+w[J-K]
        exigir(0<=b<a, datos)
        j = U[a]-b
        exigir(abs((X[a]+1)*Fraction(3)**(-j)-B-1) <= 4*len(X), datos)
        if 2*a>R:
            return 'adelanto largo', datos+(j,)
        M = 3**b*((x+1) >> a)-B
        exigir(1<=M<=4*len(X), datos)
        datos += (j, M)
        r = R-a
    e, n = negativo(M, r)
    j += e
    z = V[J-i+R]
    exigir((z+n)*Fraction(3)**j == X[R]+1, datos)
    exigir(U[i]-U[R]-w[J]+w[J-i+R]+j == 0, datos)
    if n == 1:
        exigir(M<=2**e and j>0, datos)
        return 'reunidos en menos uno', datos+(j,)
    return ('resto tras el adelanto' if d<0 else 'resto en el origen'), datos+(j,)


def comprobar(h, R, cantidad, unos):
    N = 2**(h+1)
    k = 2**(R+unos+1)
    u = -pow(3, -R, 2**(unos+1)) % 2**(unos+1)
    p0 = (2**R*u-21)*pow(81, -1, k) % k
    inicio = 7*N//8
    p = inicio+(p0-inicio)%k
    cuenta, lados, ejemplos = Counter(), Counter(), {}
    visitas = 0
    revisados = 0
    for p in range(p, min(N, p+k*cantidad), k):
        x = 81*p+20
        X, U = traza(x, h)
        exigir(factor(x+1, 2)[0] == R and (X[R]+2)%2**(unos+1)==0, x)
        revisados += 1
        for i in range(R, h+1):
            l, m = escala(x, X[i], i, U[i])
            if 5*l<=6 or 2*m>=1:
                continue
            estados = [X[i]]
            for J in range(h+1):
                nuevos = []
                for z in estados:
                    # Descartar sólo si ni todas las ramas impares bastarían.
                    if (z+1)*2**(h-J)>81*N*3**(h-J):
                        continue
                    visitas += 1
                    if z < 81*N and z!=x:
                        grupo, datos = clasificar(X, U, R, z, i, J)
                        cuenta[grupo] += 1
                        ejemplos.setdefault(grupo, datos)
                        if (z%9==2 and z<9*N) or z%81==20:
                            lados[grupo] += 1
                    if J<h:
                        nuevos.append(2*z)
                        if z%3==2:
                            nuevos.append((2*z-1)//3)
                estados = nuevos
    exigir(revisados>0, (h,R,unos))
    print('franja', h, 'racha', R, 'unos añadidos', unos, revisados, visitas)
    for grupo in sorted(cuenta):
        print(grupo, cuenta[grupo], lados[grupo], ejemplos[grupo])
    print('total', sum(cuenta.values()), sum(lados.values()))


def contrastar_negativos(r, fin):
    cuenta = Counter()
    minimo = r+1
    for M in range(1, fin+1):
        e, n = negativo(M, r)
        A = ((2*fin+1)<<r)-M
        v, w = traza(A, r)
        exigir(w[-1]+e == r and v[-1]+n == 3**w[-1]*(2*fin+1), M)
        if n == 1:
            exigir(M<=2**e, M)
        else:
            minimo = min(minimo, e)
        cuenta[n==1] += 1
    print('negativos', r, fin, 'llegan a uno', cuenta[True],
          'restantes', cuenta[False], 'mínimo de pares restante', minimo)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--alturas', type=int, required=True, nargs='+')
    parser.add_argument('--racha', type=int, required=True)
    parser.add_argument('--cantidad', type=int, required=True)
    parser.add_argument('--unos', type=int, required=True)
    args = parser.parse_args()
    contrastar_negativos(10*args.racha, args.cantidad*100)
    for h in args.alturas:
        comprobar(h, args.racha, args.cantidad, args.unos)
