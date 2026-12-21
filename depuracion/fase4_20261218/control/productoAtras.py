"""Control separado por rachas, transformada binomial e integración hacia atrás."""
from argparse import ArgumentParser
from bisect import bisect_left
from fractions import Fraction
from math import comb


UNIDAD = 10**18


def ceil_fraccion(x):
    return -((-x.numerator*UNIDAD)//x.denominator)


def base(pequeno):
    # Cada par tiene el mismo residuo que su núcleo impar.
    tabla = {1: (0, 0)}
    maximo = (Fraction(1), -1)
    for origen in range(3, pequeno, 2):
        z = origen
        pares = unos = 0
        while z >= origen:
            u = 3*z+1
            g = (u & -u).bit_length()-1
            z = u >> g
            unos += 1
            pares += g
            assert pares <= 1024
        a, b = tabla[z]
        tabla[origen] = pares+a, unos+b
        candidato = (Fraction(1 << (pares+a), origen*3**(unos+b)), -origen)
        maximo = max(maximo, candidato)
    q, i = maximo
    return -i, *tabla[-i], q


def criba():
    # Al primer corte se suprime el cono completo de descendientes.
    cortes = []
    cuenta = 2**27
    for k in range(1, 28):
        for j in range(k):
            if 3**j < 2**k <= 2*3**j:
                n = comb(k, j)
                for i, w, v in cortes:
                    if w <= j <= w+k-i:
                        n -= v*comb(k-i, j-w)
                if n:
                    assert Fraction(k*3**j, 3*(2**k-3**j)) <= 512
                    cuenta -= n*2**(27-k)
                    cortes.append((k, j, n))
    return cuenta


def pesos(altura, orden):
    # Suma explícita del polinomio mayorante en potencias de u.
    pol = [Fraction(0)]*(orden+1)
    for j in range(orden+1):
        for k in range(j+1):
            pol[k] += Fraction((-1)**k*comb(j, k), 2**min(orden, j+1))
    def uno(paso):
        longitud = 3*2**paso
        s = sum(a*Fraction(longitud, altura-4+(i+1)*longitud)
                for i, a in enumerate(pol))
        return ceil_fraccion(s)
    return uno


def estados(r, d):
    # Grilla creciente explícita. El estado 0 es el cementerio.
    v = [0]+[a << k for k in range(d+2) for a in range(2*r, 4*r) if (a << k)>3*r]
    def indice(doble):
        if doble <= 6*r:
            return 0
        return bisect_left(v, (doble+1)//2)
    table = [(indice(x), indice(3*x+r)) for x in v]
    iniciales = [indice(6*r+4*i) for i in range(1, r+1)]
    # En i pasos desde un primer valor ≤5 la magnitud no duplica por paso.
    cortes = [bisect_left(v, (3*r << (i+1))+1) for i in range(d+1)]
    return v, table, iniciales, cortes


def atras(piso, r, d, orden, datos):
    v, table, iniciales, cortes = datos
    tarifa = pesos(piso, orden)
    t = tarifa(d)
    u = [0]+[t+16*UNIDAD*(y.bit_length()-r.bit_length()+1) for y in v[1:cortes[d]]]
    for i in range(d-1, 0, -1):
        pago = tarifa(i) << (d-i)
        u = [0]+[pago+u[par]+u[impar] for par, impar in table[1:cortes[i]]]
    num = (r << d)*tarifa(0)+sum(u[j] for j in iniciales)
    return Fraction(8*num, 9*(r << d)*UNIDAD)


def superior(x):
    # 1+x+x²/2/(1−x/3)
    assert 0 <= x < 3
    return (x*x+4*x+6)/(6-2*x)


def ejecutar():
    p = ArgumentParser()
    for nombre in ("malla", "pasos", "orden", "bajo"):
        p.add_argument("--"+nombre, type=int, required=True)
    p.add_argument("--pisos", type=int, nargs="+", required=True)
    a = p.parse_args()
    r, d = a.malla, a.pasos
    assert r > 0 and r & (r-1) == 0
    assert min(a.pisos) > a.bajo > 1024 and min(a.orden, d) >= 1
    x, j, w, q = base(a.bajo)
    print(f"bajo={a.bajo} máximo_en={x} fecha={j} peso={w} residuo={q}")
    print("precio_sobre_uno_en_27", criba())
    print(f"R={r} J={d} orden={a.orden} escala={UNIDAD}")
    print("piso,interior,log_alto,alto,combinado_local,con_949_impares")
    datos = estados(r, d)
    for piso in a.pisos:
        interior = atras(piso, r, d, a.orden, datos)
        n = (piso-1).bit_length()
        f = Fraction((n+3)*2**n+piso-3, (piso-3)*2**n)
        lg = interior+4*f/3+Fraction(6, piso-6)
        media = Fraction(1024*(4*a.bajo-1024), 3*a.bajo*(a.bajo-1024))
        local = q*superior(lg+media)
        citado = q*superior(lg+Fraction(949, 3*a.bajo))
        anterior = ceil_fraccion(local) if a.bajo==2**20 and piso in (3*2**35, 3*2**39) else ""
        externo = ceil_fraccion(citado) if a.bajo==2**20 and piso==2**64 else ""
        print(piso, *(ceil_fraccion(v) for v in (interior, lg, superior(lg))), anterior, externo, sep=",")


if __name__ == "__main__":
    ejecutar()
