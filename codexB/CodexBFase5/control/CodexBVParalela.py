"""Construye dos subfamilias con primer encuentro clásico dado.

El formato de salida describe enteros grandes por las fechas de sus
impares y por el destino. La comprobación directa usa bloques de pares,
con todas las fechas originales incluidas. No necesita recorrer millones
de cifras decimales ni los archivos generados de Lean.
"""
import argparse
import csv
import sys
from functools import lru_cache

M = 589824
INICIO = 239022


def exige(test, mensaje):
    if not test:
        raise ArithmeticError(mensaje)


def T(x):
    return (3*x+1)//2 if x%2 else x//2


def prefijo(r):
    p = 0
    for _ in range(16):
        p += r%2
        r = T(r)
    return r,p


def cuatro(y):
    for i in range(4):
        a = 16*y-2**i
        if a%3 == 0 and a%9:
            return a//3
    raise ArithmeticError("No se localizó el tramo de peso uno")


@lru_cache(maxsize=4)
def anteriores(k):
    # Para el reloj de dos impares se puede usar una tabla fija
    # incluso si el usuario ha solicitado un plazo más largo.
    m = 3**(k+2)
    d = 238961 if k == 18 else 238897
    a = {}
    v = 1
    for i in range(d):
        a.setdefault((3*v)%m,i)
        v = v*2%m
    return a


def dos(k, D, y, b):
    m = 3**(k+2)
    a = (pow(2,D,m)*y-9*b)%m
    tabla = anteriores(k)
    v = 1
    for j in range(min(D,238961)):
        i = tabla.get((a-v)%m)
        if i is not None and i < j:
            return i,j
        v = v*2%m
    raise ArithmeticError("Falta un par de posiciones")


def alcanzar(r,d,w,y):
    exige(0<=r<M and y>0 and y%3 and w>=18, "Parámetros insuficientes")
    b,p = prefijo(r)
    adicionales = w-p-2
    for _ in range(adicionales):
        y = cuatro(y)
    D = d-16-4*adicionales
    i,j = dos(2+p,D,y,b)
    z, resto = divmod((y << D)-(3 << i)-(1 << j),9)
    exige(resto == 0,"Falla la división por 9")
    t, resto = divmod(z-b,3**(2+p))
    exige(t>=0 and resto == 0, "Falla el levantamiento del prefijo")
    return r+M*t


def base(v,r,s,m,n):
    exige(v>4 and v%18 in (4,16), "El vértice no admite los dos brazos universales")
    exige(min(m,n)>=INICIO, "La construcción requiere fechas desde 239022")
    x = alcanzar(r,m-41,19,(2*v) << 21)
    y = alcanzar(s,n-40,18,((v-1)//3) << 21)
    return x,y


def multiplo(x):
    return (x & -x).bit_length()-1


def camino(x,d):
    i = 0
    tramos = []
    impares = []
    anterior = 0
    while True:
        h = multiplo(x)
        u = min(h,d-i)
        # Base impar e intervalo cerrado de exponentes de dos.
        tramos.append((x >> h,h-u,h))
        x >>= u
        i += u
        if i == d:
            if u:
                anterior = 2*x
            return x,anterior,impares,tramos
        exige(x%2,"No agotó los pares")
        impares.append(i)
        anterior,x = x,3*x+1
        i += 1


def verificar(x,y,v,r,s,m,n):
    exige(x>0 and y>0 and x%M==r and y%M==s, "Falla un origen")
    a,b,I,U = camino(x,m)
    c,f,J,V = camino(y,n)
    exige((a,b,c,f)==(v,2*v,v,(v-1)//3),"Falla una llegada")
    exige(len(I)==len(J)==19,"Diferencia de pesos")
    # Cuenta parejas de sitios iguales en todo el rectángulo de fechas.
    iguales = 0
    for i,l,h in U:
        for j,u,q in V:
            if i == j:
                iguales += max(0,min(h,q)-max(l,u)+1)
    exige(iguales==1,"Cruce anterior o repetición")
    # Para cada reloj del atajo i se descuenta el número de impares
    # clásicos estrictamente anteriores. Se recuperan ambos enteros.
    def origen(d,F):
        e = 0
        for z,k in enumerate(F):
            e = 3*e+(1 << (k-z))
        valor,resto = divmod(((v//2) << (d-18))-e,3**19)
        exige(resto==0,"No se reconstruye el origen a partir del reloj")
        return valor
    exige(x==origen(m,I) and y==origen(n,J),"Reconstrucción incorrecta")
    return I,J


def ejemplos(w,v,r,s,m,n,ts):
    a,b = base(v,r,s,m,n)
    semilla = None
    for t in ts:
        exige(t>=0, "El parámetro es natural")
        x = a+((9*t) << (m-18))
        y = b+((9*t) << (n-18))
        u = v+2*3**21*t
        I,J = verificar(x,y,u,r,s,m,n)
        if semilla is None:
            semilla = I,J
        exige((I,J)==semilla,"Cambio de paridades")
        exige(m!=n or x-y==a-b,"No se conserva la distancia")
        w.writerow([v,r,s,m,n,t,u,x.bit_length(),y.bit_length(),(x-y).bit_length(),
                    " ".join(map(str,I))," ".join(map(str,J))])


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--caso",nargs=5,type=int,metavar=("V","R","S","M","N"))
    p.add_argument("--parametros",nargs="+",type=int,default=[0,1,3,27])
    a = p.parse_args()
    w = csv.writer(sys.stdout,lineterminator="\n")
    w.writerow(["v_inicial","r","s","fecha_par","fecha_impar","t","V","bits_X",
                "bits_Y","bits_distancia","impares_clasicos_X","impares_clasicos_Y"])
    casos = [a.caso] if a.caso else [
        (16,65535,524287,239022,239022),
        (22,27,327679,239025,239042),
        (40,524287,524287,239022,239022),
        (16,0,1,239023,239022)]
    for caso in casos:
        ejemplos(w,*caso,a.parametros)


if __name__ == "__main__":
    principal()

