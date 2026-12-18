"""Contraste con enteros del intervalo de altura y del cociente a plazo infinito."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import csv
from inversas import construye, limites

UNIDAD = 2**50
ALFA = 710363750770343


def logaritmo(q, n):
    x = Fraction(q-1,q+1)
    bajo = 2*sum(x**(2*i+1)/(2*i+1) for i in range(n))
    return bajo, bajo+2*x**(2*n+1)/((2*n+1)*(1-x*x))


def constante():
    x, y = logaritmo(2,72)
    u, v = logaritmo(3,72)
    assert ALFA < UNIDAD*x/v < UNIDAD*y/u < ALFA+1
    print("Piso de 2^50 log_3 2 verificado por cotas racionales",ALFA)


def decimal(x, arriba=False):
    z = x*10**10
    n = -(-z.numerator//z.denominator) if arriba else z.numerator//z.denominator
    return "%d.%010d" % divmod(n,10**10)


def leer(ruta, plazo, techo):
    datos = {}
    with ruta.open() as f:
        for fila in list(csv.reader(f))[1:]:
            j,h,d,w,c,a,b = map(int,fila)
            assert (j,h) == (plazo,techo)
            assert 0 <= a <= b < 8*UNIDAD and (d,w,c) not in datos
            datos[d,w,c] = a,b
    assert set(datos) == {(d,w,c) for d in range(4) for w in range(11,17)
                          for c in range(3**d) if d == 0 or c%3}
    return datos


def adelante(inicio, reloj, tabla, techo, plazo):
    # Multiplicidades sin redondeo hasta la primera salida por el techo o el plazo.
    destinos,barrera = tabla
    conteo = {inicio:1}
    finales = Counter()
    for j in range(16,plazo+1):
        sigue = Counter()
        for (w,c), cantidad in conteo.items():
            if w < barrera[c][j]:
                continue
            if j == plazo or w >= reloj[j]+techo:
                finales[j,w] += cantidad
            else:
                for b, y in enumerate(destinos[c]):
                    sigue[w+b,y] += cantidad
        conteo = sigue
    assert not conteo
    return finales


def miniatura(datos, plazo, techo):
    reloj = limites(plazo)
    escala = UNIDAD**(plazo-16)
    assert all(1+(j*ALFA)//UNIDAD == 1+(j*(ALFA+1))//UNIDAD == reloj[j]
               for j in range(1,plazo+1))
    for d in range(4):
        _,residuos,destinos,_,barrera = construye(plazo,d)
        for c in residuos:
            for w in range(11,17):
                finales = adelante((w,c),reloj,(destinos,barrera),techo,plazo)
                inf = sup = 0
                for (j,v), cuenta in finales.items():
                    k = v-w
                    l = j-16-k
                    z = cuenta*UNIDAD**(plazo-j)
                    base = v*UNIDAD-j*ALFA
                    inf += z * ALFA**k * (UNIDAD-ALFA-1)**l * max(0,base-j-d*(UNIDAD-ALFA))
                    sup += z * (ALFA+1)**k * (UNIDAD-ALFA)**l * (base+ALFA+1)
                a,b = datos[d,w,c]
                assert a*escala <= inf <= sup <= b*escala
                # A cada redondeo se pierde como máximo una unidad por nivel, salvo el factor de masa superior.
                assert inf-a*escala <= plazo*escala and b*escala-sup <= plazo*escala
    print("Contraste hacia delante sin redondeos intermedios",len(datos),"estados a plazo",plazo)


def conteo(ruta):
    medidas = {}
    with ruta.open() as f:
        for fila in list(csv.reader(f))[1:]:
            w,c,n,a,*precios = map(int,fila)
            assert (w,c) not in medidas and n>0 and len(precios)==4 and min(precios)>0
            medidas[w,c] = precios
    assert len(medidas)==53
    return medidas


def factor(v, d, clave):
    w,c = clave
    a,b = v[d,w,c%3**d]
    assert 0<a<=b
    # El denominador común de todos los componentes es U^17.
    return (a*2**16*ALFA**w*(UNIDAD-ALFA-1)**(16-w),
            b*2**16*(ALFA+1)**w*(UNIDAD-ALFA)**(16-w))


def cociente(f, g):
    return Fraction(f[0],g[1]),Fraction(f[1],g[0])


def intervalo(f):
    return decimal(f[0]),decimal(f[1],True)


def ejecutar(evidencia):
    constante()
    cortes = {160:16,65536:256,1048576:1024}
    datos = {h:leer(evidencia/f"altura{h}.csv",h,t) for h,t in cortes.items()}
    miniatura(datos[160],160,16)
    cuenta = {h:conteo(evidencia/f"padres{h}.csv") for h in (160,8192)}
    claves = sorted(cuenta[160])
    assert set(claves)==set(cuenta[8192])
    piloto = (11,574085%27)
    vecino = (11,22)
    assert piloto==(11,11)
    for d in range(4):
        for k in claves:
            fs = [factor(x,d,k) for x in datos.values()]
            assert max(x for x,_ in fs) <= min(y for _,y in fs)
        for h, v in datos.items():
            fp, fv = factor(v,d,piloto),factor(v,d,vecino)
            print("D",d,"plazo",h,"cociente límite 212383/1695",*intervalo(cociente(fp,fv)))
        finales = {k:factor(datos[1048576],d,k) for k in claves}
        for h,tabla in cuenta.items():
            ok = 0
            total = 0
            for k,l in combinations(claves,2):
                a,b = cociente(finales[k],finales[l])
                ok += int(a<=Fraction(tabla[k][d],tabla[l][d])<=b)
                total += 1
            print("D",d,"plazo",h,"pares dentro del intervalo",ok,"de",total,
                  "cociente observado 212383/1695",decimal(Fraction(tabla[piloto][d],tabla[vecino][d])))
        den = UNIDAD**17
        print("D",d,"factor inicial escalado del piloto",*intervalo(tuple(Fraction(x,den) for x in finales[piloto])))
    print("Los contrastes a tiempo finito usan densidades de la criba truncada")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Se requieren verificaciones activas")
    p = ArgumentParser(description=__doc__)
    p.add_argument("--evidencia", required=True, type=Path)
    ejecutar(**vars(p.parse_args()))
