"""Primeras fechas sin huecos. Certificar clases y contrastar índices enteros."""
import argparse

from control_derechas import elegido
from control_fecha_red import clase, verificar
from control_regreso_total import exigir
from reloj_terminales import F, recorrido
from control_segunda_hoja import lectores

M = 3**60
K = 2**110*M


def referencia(a):
    b = 2**112
    p = (2**110*pow(3, -109, 4)-21)*pow(81, -1, b)%b
    p += b*((a-p)*pow(b, -1, M)%M)
    exigir(F(81*p+20)%4 == 3 and p < 4*K, a)
    return p


def vertical(a, b, p, k):
    if b*(81*p+21) != (a+1)*81*k:
        exigir(b % (4*((a+1)&-(a+1))) == 0, (a, b))
    return F(a)%4 == 3


def invertir(p, k, hoja, plazo, cota, color):
    # Cada par (a, b) denota a+bn cuando el índice varía como p+kn, n≥0.
    # Cada tope tiene denominador den multiplicado por la potencia de dos del nivel.
    num, den = cota
    topes = [(81*num*p, 81*num*k)]
    for _ in range(plazo):
        a, b = topes[-1]
        topes.append((3*a, 3*b))

    def cabe(z, i):
        a, b = z
        f, g = topes[plazo-i]
        return (den*(a+1) << (plazo-i)) <= f or (den*b << (plazo-i)) <= g

    cola = [hoja]
    libres = set(cola)
    while cola:
        a, b = cola.pop()
        exigir(b%6==0, plazo)
        padres = [(2*a, 2*b)]
        if a%2:
            padres.append(((3*a+1)//2, 3*b//2))
        if a%3==1:
            padres.append(((4*a-1)//3, 4*b//3))
        if not color or vertical(a, b, p, k):
            padres.append((2*a+1, 2*b))
        for v in padres:
            if cabe(v, 0) and v not in libres:
                libres.add(v)
                cola.append(v)
    estados = libres
    n = 0
    posibles = set()
    seguros = set()
    for i in range(plazo+1):
        n+=len(estados)
        nuevos = set()
        for a, b in estados:
            exigir(b%81==0, (plazo, i))
            for m, r in [(9, 2), (81, 20)]:
                if a%m!=r or (m==81 and (a, b)==(81*p+20, 81*k)):
                    continue
                if den*a>=num*m*p and den*b>=num*m*k:
                    continue
                posibles.add(i)
                if color and a<m*p and b<=m*k:
                    exigir(b%648==0, (plazo, i))
                    if elegido(2*(a//m)+int(m==81)):
                        seguros.add((i, m, a, b))
            if i<plazo:
                for z in [(2*a, 2*b)]+([((2*a-1)//3, 2*b//3)] if a%3==2 else []):
                    if cabe(z, i+1):
                        nuevos.add(z)
        estados = nuevos
    return n, posibles, seguros


# Orden cronológico desde d = 1. Los residuos son datos para comprobar.
RESIDUOS = (
    12,
    8,
    36924297119401126330926861788,
    3919655922104487076425613433,
    8712041602517625229109219780,
    11,
    5263815235143779141313370081,
    4084200729796494055241030627,
    5,
    16632243823090272901244235474,
    32212597173751089946872227363,
    34322836615613716470434115644,
    26675791963468098202906560473,
    13318525259694812882072153922,
    35385306953532316947134162669,
    22464106596027040180129836244,
    29568491414198521215864573552,
    34181982468034617856787930518,
    31969085545630290497345566305,
    16783210295254033462792465925,
    26661378102949406429739425749,
)


def extremo(h, r, a, superior):
    modulo = 2**(r+2)
    p = (2**r*pow(3, 1-r, 4)-21)*pow(81, -1, modulo) % modulo
    p += modulo*((a-p)*pow(modulo, -1, M) % M)
    paso = M*modulo
    N = 2**(h+1)
    inferior = N-2**(h-12)
    p = inferior+(p-inferior)%paso
    if superior:
        p += (N-1-p)//paso*paso
    exigir(inferior <= p < N and 4096*N<=4097*p, (h, r))
    return p


def cortas(d, h):
    a = RESIDUOS[d-1]
    p0 = referencia(a)
    n, posibles, seguros = invertir(p0, K, (54*p0+13, 54*K), d, (4097, 4096), True)
    exigir(posibles == {d} and seguros, (d, posibles))
    i, m, base, pendiente = min(seguros)
    exigir(i == d, i)
    controles = 0
    for r in (110, 133):
        for alto in (False, True):
            p = extremo(h, r, a, alto)
            x = 81*p+20
            delta, resto = divmod(p-p0, K)
            exigir(delta>=0 and resto==0 and F(x)%4==3, d)
            s = 54*p+13
            v, _ = lectores(p, s, d)
            exigir(v.pop(2*p+1) == 0, d)
            y = base+pendiente*delta
            codigo = 2*(y//m)+int(m==81)
            exigir(min(v.values()) == v[codigo] == d and elegido(codigo) and codigo<2*p+1, d)
            exigir(s in recorrido(y, d)[0] and s not in recorrido(y, d-1)[0], d)
            exigir(recorrido(x, d)[0] == [s], d)
            controles += 1
    print('primera', d, n, len(seguros), m, controles, flush = True)


def intermedias(d):
    R = d-3
    p0, k = clase(d)
    y = 3**R*((81*p0+21)//2**R)-1
    t = y//2
    pendiente = 3**R*81*k//2**(R+1)
    n, posibles, _ = invertir(p0, k, (t, pendiente), d-1, (2, 1), False)
    exigir(not posibles, (d, posibles))
    h = k.bit_length()+4
    menor = 2**h+(p0-2**h)%k
    mayor = menor+(2**(h+1)-1-menor)//k*k
    exigir(2**h<=menor<mayor<2**(h+1), d)
    for p in (menor, mayor):
        x = 81*p+20
        Z = verificar(p, d)
        exigir(Z+1 > 3*(54*p+14), d)
        s, hoja = recorrido(x, d-1)[0]
        exigir(s==54*p+13 and hoja == t+pendiente*((p-p0)//k), d)
        exigir(min(recorrido(x, d)[0])==s, d)
        v, _ = lectores(p, hoja, d-1)
        exigir(v == {2*p+1: R-1}, d)
    print('segunda', d, n, h, 2, flush = True)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--primera', type = int, required = True)
    parser.add_argument('--ultima', type = int, required = True)
    parser.add_argument('--altura-corta', type = int, required = True)
    args = parser.parse_args()
    exigir(1<=args.primera<=args.ultima and args.altura_corta>=270, args)
    for d in range(args.primera, args.ultima+1):
        if d<=len(RESIDUOS):
            cortas(d, args.altura_corta)
        else:
            intermedias(d)
