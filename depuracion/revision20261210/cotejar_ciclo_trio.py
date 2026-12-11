"""Cuenta el ciclo de numeradores y verifica la pendiente del trío sin construir la rampa."""
import argparse
from math import gcd
from fractions import Fraction

from cotejar_cuarto_protegido import ANCLAS, COLAS, DENOMINADOR, pasos_fisicos, residuo

PERIODO = 179802
PESO = 89584


def paso(n):
    return (3*n+DENOMINADOR)//2 if n%2 else n//2


def tabla_ciclo(inicio):
    orbitas = []
    pesos = [0]
    n = inicio
    for _ in range(PERIODO):
        orbitas.append(n)
        pesos.append(pesos[-1]+n%2)
        n = paso(n)
    assert n == inicio and pesos[-1] == PESO
    assert len(set(orbitas)) == PERIODO
    return orbitas, pesos


def saltos(bits):
    tabla = []
    for z in range(2**bits):
        n,s = z,0
        for _ in range(bits):
            impar = n & 1
            s += impar
            n = ((n*(1+2*impar)+DENOMINADOR*impar) >> 1)
        tabla.append((3**s,s,n))
    return tabla


def avanzar_bloques(n, longitud, bits, tabla):
    s = 0
    for _ in range(longitud//bits):
        alto, bajo = divmod(n,2**bits)
        potencia, peso, resto = tabla[bajo]
        n = potencia*alto+resto
        s += peso
    for _ in range(longitud%bits):
        s += n%2
        n = paso(n)
    return n,s


def reloj_cola(k, b, fecha, ciclo):
    sitios, pesos = ciclo
    vueltas,i = divmod(20*k-fecha,PERIODO)
    s = 8 + vueltas*PESO + pesos[i]
    modulo = 2**34
    inv = pow(DENOMINADOR,-1,modulo)
    p = -b*inv % modulo
    z = sitios[i]*inv % modulo
    u = z + pow(3,s-13*k,modulo)*(residuo(COLAS[0])-p)
    cola = pasos_fisicos(u%modulo,34)
    return s,cola


def verificar(vueltas, bits):
    primero = tabla_ciclo(12046)
    segundo = tabla_ciclo(263800)
    assert primero[0][68880] == 263800 and primero[1][68880] == 34330
    assert min(primero[0]) == 7 and max(primero[0]) == 87379895452
    assert max(PERIODO*s-PESO*i for i,s in enumerate(primero[1])) == 18544744
    assert max(PERIODO*s-PESO*i for i,s in enumerate(segundo[1])) == 16488004
    tabla = saltos(bits)
    assert avanzar_bloques(12046,68880,bits,tabla) == (263800,34330)
    assert avanzar_bloques(263800,110922,bits,tabla) == (12046,55254)
    fase = PERIODO//gcd(20,PERIODO)
    alza = 13*fase-20*fase*PESO//PERIODO
    assert alza == 272873 and Fraction(alza,fase)==13-Fraction(20*PESO,PERIODO)
    periodo_k = fase*2**24
    print(f'Ciclo de {PERIODO} sitios distintos, peso {PESO}, mínimo 7, máximo 87379895452. '
          f'Enlace de anclas en 68880 pasos. Segundo cálculo por bloques de {bits} bits.')
    for ancla,ciclo in zip(ANCLAS,[primero,segundo]):
        b,_,superior,fecha,_,_ = ancla
        assert (DENOMINADOR*residuo(COLAS[0])+b)%512 == 256
        for k in vueltas:
            s, cola = reloj_cola(k,b,fecha,ciclo)
            total = s+cola.count('1')
            nuevo, cola_nueva = reloj_cola(k+periodo_k,b,fecha,ciclo)
            assert cola_nueva == cola and nuevo-s==20*periodo_k*PESO//PERIODO
            if k<=100:
                m = residuo(superior*k+COLAS[1])+2**(20*k+34)
                for i in [1,2,3]:
                    w = pasos_fisicos(m-i,20*k+34)
                    assert w.count('1') == total and w[-34:] == cola
            print(f'B={b}, k={k}: peso trío={total}, ventaja del candidato={22+13*k-total}, '
                  f'peso en la cola de 34={cola.count("1")}.')
    assert 20000*PESO <= 9965*PERIODO
    assert Fraction(3**9965,2**20000) < Fraction(55,1000)**1000


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--vueltas', nargs='+', type=int, required=True)
    ap.add_argument('--bits', type=int, required=True)
    args = ap.parse_args()
    if min(args.vueltas)<1 or not 1<=args.bits<=16:
        ap.error('Use vueltas positivas y entre uno y 16 bits por bloque.')
    verificar(args.vueltas,args.bits)
