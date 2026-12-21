"""Contrastar propagación y fórmula inversa en las leyes ternarias finitas."""
from argparse import ArgumentParser
from fractions import Fraction


def estacionarias(fin):
    # Numeradores de la probabilidad por resto. El denominador es común.
    p, escala = [1], 1
    yield p, escala
    for s in range(1, fin+1):
        modulo = 3**s
        ciclo = []
        y = 1
        while not ciclo or y != 1:
            ciclo.append(y)
            y = (2*y)%modulo
        assert len(ciclo) == 2*3**(s-1)
        # 2P_s(y)=P_s(2y)+b(y). Resolver al regresar al primer sitio.
        aporte = [p[(2*y-1)//3%len(p)] if y%3 == 2 else 0 for y in ciclo]
        factor = 2**len(ciclo)-1
        valor = 0
        for b in aporte:
            valor = 2*valor+b
        q = [0]*modulo
        for y, b in zip(ciclo, aporte):
            q[y] = valor
            valor = 2*valor-factor*b
        assert valor == q[1] and min(q) >= 0 and sum(q) == escala*factor
        assert all(sum(q[i::len(p)]) == factor*p[i] for i in range(len(p)))
        p, escala = q, escala*factor
        yield p, escala


def avanzar(p):
    n = len(p)
    u = (n+1)//2
    nuevo = [0]*n
    for x, valor in enumerate(p):
        nuevo[x*u%n] += valor
        nuevo[(3*x+1)*u%n] += valor
    return nuevo


def invertir(p, d):
    salida = [0]*(len(p)*3**d)
    dos = 2**d
    for bits in range(dos):
        tres = 3**bits.bit_count()
        a = 0
        for i in range(d):
            if bits >> i & 1:
                a = 3*a+2**i
        for y in range(a*pow(dos,-1,tres)%tres, len(salida), tres):
            x = (dos*y-a)//tres
            assert x >= 0 and tres*x+a == dos*y
            salida[y] += tres*p[x%len(p)]
            z = x
            for i in range(d):
                assert z%2 == (bits >> i & 1)
                z = (3*z+1)//2 if z%2 else z//2
            assert z == y
    return salida


def verificar(s, d, leyes):
    p, den = leyes[s]
    q, escala = leyes[s+d]
    assert avanzar(q) == [2*y for y in q]
    a = p*3**d
    b = a
    for _ in range(d):
        b = avanzar(b)
    assert b == invertir(p, d)
    assert sum(b) == 2**d*3**d*den
    def error(v):
        total = sum(v)
        return Fraction(sum(abs(x*escala-y*total) for x,y in zip(v,q)),escala*total)
    e, f = error(a), error(b)
    assert f <= e <= 2
    return len(q), int(10**9*e), int(10**9*f)


if __name__ == "__main__":
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("--nivel", type=int, required=True)
    arg.add_argument("--pasos", type=int, required=True)
    op = arg.parse_args()
    assert op.nivel >= 1 and op.pasos >= 1 and op.nivel+op.pasos <= 10
    assert 2**19 < 3**12 and 3**3 < 2**5
    assert Fraction(1,6)-Fraction(39,149*128)-Fraction(110*5,149*24) == Fraction(619,57216)
    assert Fraction(619,57216) > Fraction(1,100)
    leyes = list(estacionarias(op.nivel+op.pasos))
    print("nivel,pasos,restos,piso_1e9_L1_antes,piso_1e9_L1_despues")
    for s in range(op.nivel+1):
        for d in range(1,op.pasos+1):
            print(s,d,*verificar(s,d,leyes),sep=",")
