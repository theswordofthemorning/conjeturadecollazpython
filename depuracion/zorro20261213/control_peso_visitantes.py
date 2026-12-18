"""Distinguir riesgo por discordancia, encuentro físico y coincidencia de paridades."""
import argparse
from collections import Counter
from fractions import Fraction

from control_regreso_total import exigir
from control_relojes_entrantes import traza


def riesgos(m, hasta):
    # Elegir y de modo que y+1 sea divisible por 3^hasta.
    # Las m entradas después del 0 y los siete unos se recorren una sola vez.
    n = 2**(m+8)
    k = 3**hasta
    vistos = set()
    pesos = Counter()
    total = 0
    for i in range(2**m):
        y = k*((-pow(k, -1, 256))%256+256*i)-1
        v, w = traza(y, m+8)
        bits = tuple(a%2 for a in v[8:-1])
        exigir(y%256 == 254 and bits not in vistos, y)
        vistos.add(bits)
        peso = 5**sum(bits)*3**(m-sum(bits))
        total += peso
        unir = [False, False]
        for j in range(1, hasta+1):
            z = (y+1)//3**j-1
            a, b = traza(z, m+8)
            cero = any(w[t]+j == b[t] for t in range(8, m+9))
            misma = any(v[t] == a[t] for t in range(8, m+9))
            if cero:
                pesos[j] += peso
                unir[0] = True
            if misma:
                exigir(cero, (y, j))
                unir[1] = True
        pesos[tuple(unir)] += peso
    exigir(total==8**m and len(vistos)==n//256, m)
    s = Fraction(0)
    for j in range(1, hasta+1):
        z = (-pow(3, -j, 256)-1)%256
        a, b = traza(z, 8)
        h = j+7-b[8]
        r = Fraction(3, 5)**h
        exigir(pesos[j] <= total*r, (j, h))
        s += r
        print('riesgo', j, z, h, pesos[j], r)
    resto = Fraction(3,5)**(hasta+1)*Fraction(5,2)
    print('toques de cero y reuniones', m, total, sorted((a,pesos[a]) for a in pesos if isinstance(a,tuple)))
    print('suma con resto', s+resto)


def sitios(p, R, H, tope):
    N = 2**p.bit_length()
    x = 81*p+20
    X, _ = traza(x, H+2)
    exigir(X[R]%256 == 254 and X[H]%16 == 11, p)
    mejor = None
    n = 0
    for i in range(R,H+3):
        cola = [X[i]]
        for j in range(tope+1):
            siguientes = []
            for A in cola:
                n += 1
                if (A+1)*2**(tope-j)>81*N*3**(tope-j):
                    continue
                if A!=x and ((A%81==20 and A<81*N) or (A%9==2 and A<9*N)):
                    v = j, i, A
                    if mejor is None or v < mejor:
                        mejor = v
                if j<tope:
                    siguientes.append(2*A)
                    if A%3 == 2:
                        siguientes.append((2*A-1)//3)
            cola = siguientes
    if mejor:
        j, i, A = mejor
        exigir(traza(A, j)[0][-1]==X[i], mejor)
    return n, mejor


def panel(h, R, H, tope, reserva):
    m = H-R-8
    b = 2**(H+4)
    k = 3**reserva
    N = 2**(h+1)
    base = 7*N//8
    total, estados = Counter(), Counter()
    ejemplo = {}
    for i in range(2**m):
        # Todas las entradas libres de la posición R+8 a H-1.
        y = 254+256*i
        valores, pesos = traza(y, H-R)
        Y = valores[-1]
        e = pesos[-1]
        y += (11-Y)*pow(3,-e,16)%16 << (H-R)
        x = (2**R*(y+1)*pow(3,-R,b)-1)%b
        r = (x-20)*pow(81,-1,b)%b
        resultados = []
        for a in (1,k):
            p = a*(r*pow(a,-1,b)%b)
            p = base+(p-base)%(a*b)
            exigir(base<=p<N and p%a==0, (p,a))
            n, v = sitios(p,R,H,tope)
            estados[a] += n
            resultados.append(v is not None)
            if v:
                ejemplo.setdefault(a,(p,*v))
        total[tuple(resultados)] += 1
    print('panel', h, R, H, tope, reserva, sorted(total.items()))
    print('estados', sorted(estados.values()), 'primer ejemplo por brazo', list(ejemplo.values()))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--libres', type=int, required=True)
    parser.add_argument('--niveles', type=int, required=True)
    parser.add_argument('--altura', type=int, required=True)
    parser.add_argument('--racha', type=int, required=True)
    parser.add_argument('--plazo', type=int, required=True)
    parser.add_argument('--tope', type=int, required=True)
    parser.add_argument('--reserva', type=int, required=True)
    args = parser.parse_args()
    riesgos(args.libres, args.niveles)
    panel(args.altura, args.racha, args.plazo, args.tope, args.reserva)
