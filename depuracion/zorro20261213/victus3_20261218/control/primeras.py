"""Primeras visitas en reloj impar. Intervalos diádicos con error explícito."""
import argparse
from collections import defaultdict
from csv import reader
from fractions import Fraction
from pathlib import Path


BITS = 80
ESCALA = 1 << BITS
MODULO = 589824


def avanzar(x, pasos):
    for _ in range(pasos):
        x = 3*x+1
        while x % 2 == 0:
            x //= 2
    return x


def visita(x, y, limite):
    for j in range(limite+1):
        if x == y:
            return j
        x = avanzar(x, 1)
    raise AssertionError((x, y, limite))


def inverso(y, pasos, tope):
    """Otra dirección de barrido para las fechas cortas."""
    if y < tope:
        tope = y
    if not pasos or y % 3 == 0:
        return tope
    w = 2*y
    while True:
        if w % 3 == 1:
            x = (w-1)//3
            if (x+1)*2**(pasos-1) > tope*3**(pasos-1):
                return tope
            tope = inverso(x, pasos-1, tope)
        w *= 2


def verificar_filas(ruta, cantidad, corte):
    muestras = defaultdict(dict)
    abiertas = defaultdict(list)
    with ruta.open() as f:
        filas = reader(f)
        assert next(filas) == ['a', 't', 'd', 'z', 'y', 'menor', 'corto']
        for fila in filas:
            a, t, d, z, y, menor, corto = map(int, fila)
            n = a + MODULO*t
            assert avanzar(n, 1) == z and avanzar(z, d) == y
            assert 0 < menor <= corto <= n
            if y <= n:
                assert corto <= y
            visita(menor, y, 3*d+1)
            visita(corto, y, d+1)
            if t == 0 and d <= 4:
                assert inverso(y, 3*d+1, n) == menor
                assert inverso(y, d+1, n) == corto
            if d == 1:
                assert t not in muestras[a]
                muestras[a][t] = []
            caso = muestras[a][t]
            assert d == len(caso)+1
            if caso:
                assert menor <= caso[-1][1] and corto <= caso[-1][2]
            caso.append((y, menor, corto))
            if menor == n and d <= corte:
                abiertas[a,d].append((t,z))
    assert len(muestras) == 10
    print('a pendientes10 pendientes14 antes_largo antes_corto antes_ambos max_largo max_corto max_caida t_ultimo')
    totales = [0,0,0,0]
    for a, grupo in muestras.items():
        assert set(grupo) == set(range(cantidad))
        fechas = []
        for t, caso in grupo.items():
            n = a+MODULO*t
            f = [next(d for d, fila in enumerate(caso,1) if fila[i]<n)
                 for i in (1,2,0)]
            assert f[0] <= f[1] <= f[2] == len(caso)
            if n%81==10:
                assert f[0]<=2 and f[0]<f[1]
                totales[3]+=1
            for pos,(i,j) in enumerate(((0,1),(1,2),(0,2))):
                totales[pos] += f[i]<f[j]
            fechas.append((*f,t))
        print(a, *[sum(largo > d for largo,_,_,_ in fechas) for d in (10,14)],
              *[sum(f[i]<f[j] for f in fechas) for i,j in ((0,1),(1,2),(0,2))],
              *[max(f[i] for f in fechas) for i in range(3)], max(fechas)[-1])
    print("totales", *totales)
    return abiertas


def control_ciclos(d):
    # Si el mínimo m de una vuelta de p impares es ≥256, entonces
    # 2^s ≤ (3+1/256)^p y por positividad 2^s > 3^p.
    for p in range(1, d+1):
        assert 769**p < (1 << (3**p).bit_length()) * 256**p
        assert all(avanzar(y, p) != y for y in range(3, 256, 2))


def error(d):
    return 3*((1 << d)-1)


def nivel(anterior, d):
    """Un giro por las unidades, con un arranque anterior al primer dato."""
    q = 3**d
    salida = [0]*q
    inicio = BITS+d+4
    z = pow(2, inicio, q)
    valor = 0
    for i in range(inicio + 2*q//3):
        z = (z + q*(z%2))//2
        if z%3 == 2:
            valor += 3*anterior[(2*z-1)//3 % (q//3)]
        valor //= 2
        if i >= inicio:
            salida[z] = valor
    assert z == 1
    assert sum(salida) <= ESCALA*q <= sum(salida)+q*error(d)
    return salida


def fracciones(anterior, d):
    # Suma geométrica por clases de la PRIMERA brecha, sin redondear.
    q = 3**d
    p = 2*q//3
    tabla = [Fraction(0)]*q
    for z in range(q):
        if z%3:
            for g in range(1,p+1):
                x, r = divmod((2**g)*z-1,3)
                if not r:
                    tabla[z] += 3*anterior[x%(q//3)]*2**(p-g)
            tabla[z] /= 2**p-1
    assert sum(tabla) == q
    return tabla


def extremo(anterior, nuevo, d, uno):
    # Diferencia U_d-U_{d-1}, multiplicada por 4*ESCALA*z.
    q = 3**d
    delta = 4*nuevo[1]-3*anterior[1%len(anterior)]-uno
    impreciso = 7*(error(d)+error(d-1))
    # Extremos estrictos de ambos signos. Por debajo de 0 se compara la magnitud.
    grandes = [[0,1,0,1], [0,1,0,1]]
    for z in range(1,2*q+2,2):
        if z%3 == 0:
            continue
        valor = delta if z == 1 else 4*(nuevo[z%q]-anterior[z%(q//3)])
        fila = grandes[valor<0]
        num = abs(valor)
        if num*fila[1] > fila[0]*z:
            fila[2:] = fila[:2]
            fila[:2] = [num,z]
        elif num*fila[3] > fila[2]*z:
            fila[2:] = [num,z]
    datos = []
    for n,z,v,w in grandes:
        assert n*w-v*z > 2*impreciso*z*w, (d,n,z,v,w)
        datos.extend((z, intervalo(n,impreciso,4*z)))
    return datos


def intervalo(n, margen, den):
    a = ((n-margen)*10**15)//(ESCALA*den)
    b = -((-(n+margen)*10**15)//(ESCALA*den))
    assert b-a <= 2
    return f'{a}..{b}'


def principal():
    p = argparse.ArgumentParser()
    p.add_argument('--archivo', type=Path, required=True)
    p.add_argument('--ultimo', type=int, choices=range(5,16), required=True)
    p.add_argument('--cantidad', type=int, required=True)
    args = p.parse_args()
    abiertas = verificar_filas(args.archivo, args.cantidad, args.ultimo)
    control_ciclos(args.ultimo)
    exacto = [Fraction(1)]
    anterior = [ESCALA]
    uno = 4*ESCALA
    print('d z_positivo subida z_negativo bajada visto_piloto t_mayor_piloto peso_piloto (valores por 10^15)')
    for d in range(1,args.ultimo+1):
        nuevo = nivel(anterior,d)
        if d <= 5:
            exacto = fracciones(exacto,d)
            for v, x in zip(nuevo, exacto):
                assert v <= x*ESCALA <= v+error(d)
        datos = extremo(anterior, nuevo, d, uno)
        if 6<=d<=14:
            assert datos[0]==avanzar(27,d)
        if 8<=d<=14:
            assert datos[2]==avanzar(27,d-1)
        uno = 4*nuevo[1]-3*anterior[1%len(anterior)]
        vistos = abiertas[212383,d]
        if vistos:
            t,z = max(vistos, key=lambda par: Fraction(nuevo[par[1]%len(nuevo)],par[1]))
            n = nuevo[z%len(nuevo)]
            assert all((n-error(d))*y > (nuevo[y%len(nuevo)]+error(d))*z
                       for s,y in vistos if s!=t)
            print(d,*datos,len(vistos),t,intervalo(n,error(d),z))
        else:
            print(d,*datos,0,'-','-')
        anterior = nuevo


if __name__ == '__main__':
    principal()
