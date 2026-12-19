"""Contrastes finitos de los mínimos inclinados y las citas con dos relojes."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd
from itertools import combinations


def exigir(condicion, dato):
    if not condicion:
        raise ArithmeticError(dato)


def parametros():
    r = Fraction(96593625, 10**8)
    p = Fraction(19999, 20000)
    z = Fraction(94, 55)
    exigir(3**94 < (2*p)**149, p)
    exigir((1+z)**149 < (2*r)**149*z**94, z)
    exigir(8*r**60 < 1, r)
    # Cotas racionales de ln b mediante la serie de 2 atanh((b-1)/(b+1)).
    def logaritmo(b):
        v = Fraction(b-1, b+1)
        parcial = 2*sum(v**j / j for j in range(1, 51, 2))
        return parcial, parcial + 2*v**51 / (51*(1-v*v))
    a, b = logaritmo(2)
    c, d = logaritmo(3)
    exigir(Fraction(143841, 10**6) < a-d/2 <= b-c/2 < Fraction(143842, 10**6), "caída")
    exigir(4810*(b-c/2) < 999*a, "4,81")
    print("Consumo inclinado y entropía comprobados")
    print("Piso de 10^9 por 8*tasa^60", int(10**9*8*r**60))
    print("Piso de 10^9 por la caída de T", int(10**9*(a-d/2)))
    exigir(int(10**9*(a-d/2)) == int(10**9*(b-c/2)), "redondeo")


def clasico(x):
    return 3*x+1 if x % 2 else x//2


def recorrido(x, k):
    c = [x]
    for _ in range(2*k+2):
        c.append(clasico(c[-1]))
    t = [x]
    reloj = [0]
    for _ in range(k+1):
        y = t[-1]
        t.append((3*y+1)//2 if y % 2 else y//2)
        reloj.append(reloj[-1]+1+y % 2)
        exigir(t[-1] == c[reloj[-1]], (x, k))
    return t, reloj, c


def marcas(bits):
    totales = Counter()
    for x in range(1, 1 << bits):
        k = x.bit_length()-1
        xs, reloj, _ = recorrido(x, k)
        menor = 0
        for i in range(k+1):
            w = reloj[i]-i
            saldo = 149*w-94*i
            menor = min(menor, saldo)
            todos = all(149*(w-reloj[j]+j) <= 94*(i-j) for j in range(i+1))
            exigir((saldo == menor) == todos, (x, i))
            if todos:
                totales["minimos"] += 1
                ganancia = 3**w*x
                error = (xs[i] << i) - ganancia
                exigir(0 <= error <= 5000 << i and ganancia <= x << i, (x, i, w))
                totales["mas_de_5000"] += xs[i] > 5000
    print("Orígenes, mínimos, mínimos con valor > 5000", 2**bits-1,
          totales["minimos"], totales["mas_de_5000"])


def coincide(u, k, coef, alta):
    res = Counter()
    grupos = defaultdict(list)
    for a in range(1, coef+1):
        for b in range(coef-a+1):
            x = a*u+b
            t, reloj, c = recorrido(x, k)
            for i in range(k+1):
                grupos["T", t[i]].append((a, b, i, i, reloj[i]-i))
                j = reloj.index(i+int(c[i] % 2 == 0))
                grupos["C", c[i]].append((a, b, i, j, reloj[j]-j))
    for (mapa, valor), visitas in grupos.items():
        for (a,b,s,i,r), (c,d,t,j,w) in combinations(visitas, 2):
            if (a,b) == (c,d):
                continue
            iguales = (a*3**r << j) == (c*3**w << i)
            if not iguales:
                exigir(not alta, (mapa, u, valor))
                res[mapa+" distintas"] += 1
                continue
            res[mapa+" iguales"] += 1
            res[mapa+" desfasadas"] += int(s != t)
            for v in (u % ((1 << i)//gcd(a, 1 << i)), u + (1 << i)//gcd(a, 1 << i)):
                exigir(c*(v-u) % (1 << j) == 0, (u, v, c, j))
                izq = recorrido(a*v+b, k)
                der = recorrido(c*v+d, k)
                l = 0 if mapa == "T" else 2
                exigir(izq[l][s] == der[l][t], (mapa, u, v, s, t))
    return res


def citas(k, coef):
    for alta in (False, True):
        inicio = 1 << (6*k+coef+3) if alta else 1
        fin = inicio+(1 << (k+1))
        res = Counter()
        for u in range(inicio, fin):
            res.update(coincide(u, k, coef, alta))
        print("Banda", inicio, fin, "(fin excluido)")
        for m in "TC":
            print(m, "misma pendiente", res[m+" iguales"], "de ellas a distinta hora",
                  res[m+" desfasadas"], "pendientes distintas", res[m+" distintas"])


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--bits", type=int, required=True)
    p.add_argument("--coef", type=int, required=True)
    p.add_argument("--reloj", type=int, required=True)
    op = p.parse_args()
    if min(op.bits, op.coef, op.reloj) < 1:
        p.error("Parámetros positivos")
    parametros()
    marcas(op.bits)
    citas(op.reloj, op.coef)
