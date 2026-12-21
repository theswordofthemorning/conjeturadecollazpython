"""Cotas de producto en caminos sin repetir entradas. Redondeo hacia arriba."""
from argparse import ArgumentParser
from fractions import Fraction


ESCALA = 10**18


def subir(q, escala=ESCALA):
    return (q.numerator*escala+q.denominator-1)//q.denominator


def inferior(limite):
    # T^d(x)=1. El origen 1 no origina carga en este cómputo.
    tiempos = [0]*limite
    impares = [0]*limite
    mejor = Fraction(1)
    lugar = 1
    for x in range(2, limite):
        y, d, w = x, 0, 0
        while y >= x:
            assert d < 1024
            w += y%2
            y = (3*y+1)//2 if y%2 else y//2
            d += 1
        d += tiempos[y]
        w += impares[y]
        tiempos[x] = d
        impares[x] = w
        if (1 << d)*mejor.denominator > mejor.numerator*3**w*x:
            lugar = x
            mejor = Fraction(1 << d, x*3**w)
    return lugar, tiempos[lugar], impares[lugar], mejor


def prefijos(corte):
    # Cada caída por primera vez antes de la fecha 28 lleva 512 a ≤512.
    vivos = {0: 1}
    for d in range(1, corte+1):
        fila = {}
        for w, cantidad in vivos.items():
            for j in (w, w+1):
                if 3**j < 1 << d:
                    assert d*3**j <= 3*512*((1 << d)-3**j)
                else:
                    fila[j] = fila.get(j, 0)+cantidad
        vivos = fila
    return sum(vivos.values())


def tarifa(x, k, orden):
    # Cota superior de la integral de u^z/(1+u) entre 0 y 1.
    z = Fraction(x-4, 3 << k)
    a = 1/(z+1)
    suma = 0
    for j in range(orden):
        suma += a/(1 << (j+1))
        a *= (j+1)/(z+j+2)
    return subir(suma + a/(1 << orden))


def malla(r, j_max):
    # Estado v en unidades de 1/r, (2r+i)*2^a para 0≤i<2r.
    assert r > 0 and r & (r-1) == 0
    fila = {3*r+2*i: 1 for i in range(1, r+1)}
    numeros = [r, r]
    for _ in range(2, j_max+1):
        nueva = {}
        for v, n in fila.items():
            for t in (v, 3*v+r):
                if t > 6*r:
                    b = max(1, t.bit_length()-r.bit_length()-1)
                    u = ((t+(1 << b)-1) >> b) << (b-1)
                    nueva[u] = nueva.get(u, 0)+n
        fila = nueva
        numeros.append(sum(fila.values()))
    cola = 16*sum((v//r).bit_length()*n for v, n in fila.items())
    return numeros, cola


def coste(numeros, cola, r, x, orden):
    total = 0
    for j, n in enumerate(numeros):
        total = 2*total+n*tarifa(x, j, orden)
    total += cola*ESCALA
    return Fraction(8*total, 9*ESCALA*(r << (len(numeros)-1)))


def logaritmo(x, coste_interior):
    n = (x-1).bit_length()
    remate = Fraction(4, 3)*(Fraction(n+3, x-3)+Fraction(1, 1 << n))
    return coste_interior+remate+Fraction(6, x-6)


def exponencial(t):
    assert 0 <= t < 3
    return 1+t+t*t/(2*(1-t/3))


def datos():
    parser = ArgumentParser()
    parser.add_argument("--malla", type=int, required=True)
    parser.add_argument("--pasos", type=int, required=True)
    parser.add_argument("--orden", type=int, required=True)
    parser.add_argument("--pisos", type=int, nargs="+", required=True)
    parser.add_argument("--bajo", type=int, required=True)
    return parser.parse_args()


def ejecutar():
    a = datos()
    assert min(a.pisos) > a.bajo > 1024
    assert a.pasos >= 1 and a.orden >= 1
    x, d, w, q = inferior(a.bajo)
    print(f"bajo={a.bajo} máximo_en={x} fecha={d} peso={w} residuo={q}")
    print("precio_sobre_uno_en_27", prefijos(27))
    print(f"R={a.malla} J={a.pasos} orden={a.orden} escala={ESCALA}")
    print("piso,interior,log_alto,alto,combinado_local,con_949_impares")
    numeros, cola = malla(a.malla, a.pasos)
    for piso in a.pisos:
        interior = coste(numeros, cola, a.malla, piso, a.orden)
        log_alto = logaritmo(piso, interior)
        factor = exponencial(log_alto)
        combinado = q*exponencial(log_alto+Fraction(1024, a.bajo-1024)+Fraction(1024, 3*a.bajo))
        record = q*exponencial(log_alto+Fraction(949, 3*a.bajo))
        anterior = subir(combinado) if a.bajo==2**20 and piso in (3*2**35, 3*2**39) else ""
        externo = subir(record) if a.bajo==2**20 and piso==2**64 else ""
        print(piso, *(subir(v) for v in (interior, log_alto, factor)), anterior, externo, sep=",")


if __name__ == "__main__":
    ejecutar()
