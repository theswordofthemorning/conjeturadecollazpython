"""Márgenes racionales de los encuentros. Sin usar tablas ni objetos de Lean."""

from fractions import Fraction as F
from math import isqrt


P0 = 683381996816440
Q0 = 431166034846567
P = 6815479227973696
Q = 4300088629776831
p = 766512153894657
q = 483615324366283


def desarrollo(b):
    # Integral de 2/(1-t^2) desde 0 hasta 1/b.
    parcial = sum(F(2, i*b**i) for i in range(1, 84, 2))
    resto = F(2, 85*b**83*(b*b-1))
    return parcial, parcial+resto


def coeficientes():
    u, v = desarrollo(5)  # log(3/2)
    r, s = desarrollo(7)  # log(4/3)
    l2, h2 = u+r, v+s
    l3, h3 = 2*u+r, 2*v+s
    inferior, superior = l3/h2, h3/l2
    assert F(p, q) < inferior < superior < F(P, Q) < F(P0, Q0)
    assert P*q-Q*p == P0*q-Q0*p == 1
    assert Q == Q0+8*q and P == P0+8*p
    error0 = P0-inferior*Q0
    error = P-inferior*Q
    assert (519686666000000+600118)*error0 < 1
    assert 10**18*error < 637
    assert error0 < F(1925, 10**18)
    assert F(Q, 3*2**64) < 10**11*l2/Q0
    print("Reloj,entero_inferior,error_en_unidades_de_10^-18")
    for k, a, b in [("A", P0, Q0), ("A-G", P, Q)]:
        cota = (a-b*inferior)*10**18
        assert int(cota) == int((a-b*superior)*10**18)
        print(k, int(cota), int(cota)+1, sep=",")

    print("Ultimo_control,impares,techo_delta_en_10^-9")
    anterior = 0
    for caida in (2, 3, 4, 8):
        final = 550000000000000*caida+5500136 if caida < 8 else Q
        # Por linealidad, basta ensayar los dos extremos de cada intervalo.
        delta = max(F(1925, 10**18)*(final-i)+F(8*i, Q)-caida
                    for i in (anterior, final))
        costo = Q*(F(100000001, 100000000)+delta)+8*Q0
        assert costo < 8334000000000000
        print(caida, final, -int((-10**9*delta)//1), sep=",")
        anterior = final
    assert F(8334100000000000, Q0) < F(1933, 100)
    assert 1933*10**16+637*10**15 < 20*10**18
    assert 1933*10**16+637*10470000000000000 < 26*10**18
    r = F(Q, 10781274)
    assert 19971**2 < r < 19972**2
    m = 2**64
    print("X,R,techo_al_piso")
    for b in (1, 2301, 10781274, Q):
        print(m, b, isqrt((m-1)//2*18*b), sep=",")


def pasos_cercanos():
    # Para un defecto v, el desfase h es único módulo P.
    print("Defecto_maximo,primer_positivo,ultimo_negativo")
    for a, b, limite in [(P0, Q0, 1), (P, Q, 25), (P, Q, 26)]:
        inv = pow(b, -1, a)
        residuos = [(v*inv) % a for v in range(1, limite+1)]
        primero = min(residuos)
        ultimo = max(residuos)-a
        if limite <= 25:
            assert primero == 600251839738223
            assert ultimo == -83130157078217
        else:
            assert primero == 517121682660006
        print(limite, primero, ultimo, sep=",")
    # Cada comparación con la recta crítica es exacta, por potencias enteras.
    pisos = []
    for i in range(1, 401):
        u = next(j for j in range(i+1) if 3**j > 2**i)-1
        assert (4961*i)//7863 == (q*i)//p == (Q*i)//P == (Q0*i)//P0 == u
        assert 501*3**u < 500*2**i and 501*2**i < 500*3**(u+1)
        pisos.append(u)
    print("Signo,menor_defecto_positivo,h,d")
    for signo, esperado, imps in [(1, 32250044516227, 5), (-1, 12954181352084, 2)]:
        v, h, d = min(((Q*i) % P, i, Q*i//P)
                      for i in range(signo, signo*401, signo))
        assert v == esperado and v == Q*h-P*d
        assert 1933*10**16+637*imps*10**28 < v*10**18
        print(signo, v, h, d, sep=",")
    print("Comparaciones,coinciden_hasta_390,coinciden_hasta_400")
    print("pisos", len(pisos[:390]), len(pisos), sep=",")


def mapas():
    print("Hasta_x,fechas_por_x,extremos_de_vueltas")
    vueltas = 0
    for x in range(1, 4097):
        a = b = x
        w = n = c = 0
        for j in range(81):
            while n < j+w:
                if b % 2:
                    c += 1
                    b = 3*b+1
                else:
                    b //= 2
                n += 1
            assert a == b and c == w and n == j+w
            if a == x and j:
                vueltas += 1
            w += a % 2
            a = (3*a+1)//2 if a % 2 else a//2
    print(4096, 81, vueltas, sep=",")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Activar las aserciones")
    coeficientes()
    pasos_cercanos()
    mapas()
