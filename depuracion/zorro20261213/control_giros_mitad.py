"""Comprobar los giros con progresiones afines y fabricar ejemplos de cada récord."""
import argparse
from fractions import Fraction as Q

from control_cierre_techo import valor
from control_regreso_total import exigir
from giros_mitad import giros, atomo, parcial, intervalo
from precio_mitad import recorrer, razon


def resolver(a, b, d, modulo, resto, divisor):
    # (a*n+b)/d ≡ resto módulo modulo.
    m = d*modulo//divisor
    exigir((resto*d-b) % divisor == 0, (a, b, d, modulo, resto))
    return ((resto*d-b)//divisor*pow(a//divisor, -1, m)) % m, m


def ejemplo(derecha, i, a, b, d, q):
    # Parar en el récord. Hacer escapar inmediatamente la rama contraria.
    if derecha:
        n, m = resolver(a, b, d, 32, 7, 2)
        otro = 3
    else:
        n, m = resolver(a, b, d, 3, 0, 1)
        otro = 4
    n += m*((-n*pow(m, -1, otro)) % otro)
    n += otro*m*(20*(i+1))
    u, _, par = recorrer(n, derecha)
    v, _, _ = recorrer(n, not derecha)
    exigir(v == 0 and u*d == a*n+b and razon(par) == q, (derecha, i, n, q, u, v, par))
    print('D' if derecha else 'I', i, 'q', q, 'n', n, 'm', u)


def probar(derecha, pasos, bits):
    g = giros(derecha)
    a, b, d = (18, 13, 1) if derecha else (16, 11, 1)
    anterior = Q(1)
    for i in range(pasos):
        s, minimo, llega, para = next(g)
        exigir(s == Q(a, 24*d) and llega == Q(1, d), (s, llega, a, d))
        if minimo < anterior:
            ejemplo(derecha, i, a, b, d, 1/minimo)
            anterior = minimo
        if not derecha:
            n, _ = resolver(a, b, d, 1, 0, 1)
            n += 20*(i+1)*d
            paradas = siguen = 0
            for k in range(n, n+3*d, d):
                x = (a*k+b)//d
                M = 24*k+16
                if x % 3 == 0 or (x % 3 == 1 and 4*x-1 > 3*M):
                    paradas += 1
                elif x % 3 == 1:
                    siguen += 1
                    factor = 4
                elif 2*((2*x-1)//3) > M:
                    siguen += 1
                    factor = 2
            exigir(siguen == 1 and 3*d*para == paradas, (i, a, b, d, paradas, siguen))
            a, b, d = factor*a, factor*b-d, 3*d
        else:
            n, _ = resolver(a, b, d, 2, 1, 2)
            n += 20*(i+1)*d
            tabla = {}
            siguen = 0
            for k in range(n, n+(1 << bits)*d, d):
                x = (a*k+b)//d
                r = ((x+1) & -(x+1)).bit_length()-1
                M = 24*k+16
                if valor(x) % 4 == 1:
                    continue
                if x % 4 == 1 and 3*x+1 <= 2*M:
                    continue
                y = x if 3*x+1 > 2*M else (3*x+1)//2
                if y % 4 == 1:
                    siguen += 1
                    factor = 4 if y == x else 8
                elif r < bits:
                    tabla[r] = tabla.get(r, 0)+1
            exigir(siguen*factor == 1 << bits, (i, a, b, d, siguen))
            primero = 2 if factor == 4 else 3
            for r in range(primero, bits):
                exigir(tabla.get(r) == 1 << (bits-r-1), (i, r, tabla))
            masa = Q(sum(tabla.values()), 1 << bits)+Q(1, 1 << bits)
            exigir(masa == d*para, (i, masa, para))
            u, v = (3, 1) if factor == 4 else (9, 5)
            a, b, d = u*a, u*b+v*d, factor*d


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--pasos', type=int, required=True)
    p.add_argument('--bits', type=int, required=True)
    p.add_argument('--cifras', type=int, required=True)
    z = p.parse_args()
    exigir(z.pasos >= 8 and z.bits >= 4 and z.cifras >= 1, vars(z))
    for derecha in (False, True):
        probar(derecha, z.pasos, z.bits)
    masas, error = parcial(z.pasos)
    exigir(0 < sum(masas.values()) <= 1-error, (masas, error))
    print('pasos', z.pasos, 'bits', z.bits, 'unidades de 10^(-%d)' % z.cifras)
    print('activaciones', intervalo(sum(masas.values()), error, z.cifras))
    print('terminales', intervalo(sum(q*p/2 for q, p in masas.items()), error, z.cifras))
    for q in sorted(masas)[:7]:
        m = atomo(q)
        exigir(masas[q] <= m <= masas[q]+error, (q, m, masas[q]))
        print('q', q, 'activaciones', m, 'terminales', q*m/2)


if __name__ == '__main__':
    main()
