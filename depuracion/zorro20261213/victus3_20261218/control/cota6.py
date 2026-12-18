"""Primera fecha sin límite de reloj en las progresiones de seis."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from math import comb
from pathlib import Path
import csv

from inversas import decimal
from racha6 import N, A, X, avanzar, clase


def leer(ruta):
    with ruta.open() as entrada:
        for nombre,*fila in csv.reader(entrada):
            yield nombre,tuple(map(int,fila))


def contar_negativas(maximo):
    # Por inversas individuales, sin los bloques de negativas6.cpp.
    pila = [(2,1,0)]
    while pila:
        z,r,i = pila.pop()
        assert 1<z<=2**r
        if z%2:
            yield r,z,i
        if r<maximo:
            pila.append((2*z,r+1,i))
        if z%3==1:
            pila.append(((2*z+1)//3,r,i+1))


def confirmar(raices,neg):
    # Contraste hasta j=64. Agotar los factores conocidos agrupando
    # todos los pares que preceden a la siguiente inversión impar.
    datos = []
    cuenta = Counter()
    for r,z,i in [(0,1,0),*contar_negativas(30)]:
        if r:
            cuenta[r] += 1
        pila = [(((X+1)<<r)-z,r,34)]
        while pila:
            y,j,e = pila.pop()
            if e==0:
                datos.append((j,y,int(r>0)))
                if r:
                    assert (r,z,i)==(8,115,2)
                continue
            if not y%3:
                continue
            for b in range(1 if y%3==2 else 2,64-j-e+2,2):
                w = (y<<b)-1
                assert not w%3
                pila.append((w//3,j+b,e-1))
    assert all(cuenta[i]==neg[i] for i in range(31))
    assert sorted(datos)==sorted(raices)
    y = avanzar(N,16)[0]
    assert avanzar(y,7)[0]==avanzar(3*y+2,7)[0]==avanzar(N,23)[0]
    assert avanzar(235651173875060415,17)==(N+99*A,11)
    assert 235651173875060415<N+99*A and 2**59<A*243
    print("Raíces comprobadas hasta j=64",len(datos),"desvíos",sum(v[2] for v in datos))


def frontera(ruta):
    raices = []
    neg, completas, parciales = Counter(),Counter(),Counter()
    for nombre,r in leer(ruta):
        if nombre=="raiz":
            j,b,y,d = r
            raices.append((j,(b<<64)+y,d))
        elif nombre=="cortes":
            corte,largo = r
        elif nombre=="negativa":
            neg[r[0]] = r[1]
        elif nombre=="frontera":
            i,a,b,u,v = r
            if a+b:
                completas[i] = a+b
            if u+v:
                parciales[i] = u+v
        elif nombre=="igualdad":
            assert r==(1,0)
        else:
            raise ValueError(nombre)
    assert (corte,largo)==(73,52)
    assert min(completas)==54 and max(completas)<corte
    assert Counter(j for j,_,_ in raices)=={j:a for j,a in completas.items() if j<=64}
    confirmar(raices,neg)
    altos = A*A*F(4,15)**34*(sum(F(neg[i],4**i) for i in range(corte-34,largo))+F(1,2**largo))
    abiertos = F(A*A,4**corte)*sum(F(16,15)**i*n for i,n in parciales.items())
    print("Frontera",sum(completas.values()),"completas",sum(parciales.values()),"incompletas")
    return completas,altos,abiertos


def umbral(q):
    return (A*3**q).bit_length()-1


def posterior(j,plazo):
    # Listas de palabras completas que consiguen el primer cruce en cada cifra.
    # Dos métodos. Se propaga un frente de pares (d,q) y se coteja con el
    # total binomial menos todas las prolongaciones de un primer cruce anterior.
    gastos = Counter()
    vivos = Counter({0:1})
    for d in range(1,plazo+1):
        sucesores = Counter(vivos)
        for q,a in vivos.items():
            if 2**(j+d)<A*3**(q+1):
                assert j+d==umbral(q+1)
                gastos[q+1] += a
            else:
                sucesores[q+1] += a
        vivos = sucesores
    potencial = F(A*A*sum(a*3**q for q,a in vivos.items()),4**(j+plazo))
    prima = F(A*A,4**j)
    for q in range(1,plazo+1):
        d = umbral(q)-j
        if q<=d<=plazo:
            cuenta = comb(d-1,q-1)-sum(n*comb(d-1-umbral(i)+j,q-i-1)
                                     for i,n in gastos.items() if i<q)
            assert gastos[q]==cuenta
            prima -= F(A*A*cuenta*3**q,4**(j+d))
    assert prima==potencial
    return gastos,potencial


def verificar_clases(anterior,otras,pagos):
    for tipo,r in leer(anterior):
        if tipo=="cifra":
            q,n,_ = r
            assert pagos[q]==n
        elif tipo=="cobertura":
            q,l,vieja,veinte = r
            assert q==20 and l==3**20 and l-vieja==3367742802 and veinte-vieja==62
    nuevos = []
    for tipo,r in leer(otras):
        if tipo=="palabras":
            q,n = r
            assert pagos[q]==n+3*(q==22)
        elif tipo=="directa":
            cuenta,unicos,previos,neto,directa = r
            assert cuenta==veinte and neto==unicos-previos and directa==cuenta*9+neto
        elif tipo=="desvio":
            y,k,previo = r
            assert previo==0 and 0<=k<3**22 and k not in nuevos
            m = (((y+1+(k<<64))//3**22)<<22)-1
            assert 0<m<N+A*k and 2**86<A*3**22
            assert avanzar(m,22)==(y+(k<<64),22)
            assert avanzar(y,56)==(((X+1)<<8)-115,34)
            assert ((3**34*k)<<8)+avanzar(y,56)[0]==avanzar(m,78)[0]
            t = (clase(2)-k)*pow(3,-22,16)%16
            n = N+A*(k+t*3**22)
            s = m+(t<<86)
            assert avanzar(s,88)==(avanzar(n,44)[0],58)
            assert avanzar(n,44)[1]==30
            nuevos.append(k)
        else:
            raise ValueError(tipo)
    assert len(nuevos)==3 and directa==1093284382 and pagos[23]==0
    print("Hasta 20 cifras",veinte,"de",3**20,"antiguas",vieja,"adicionales",veinte-vieja)
    print("Hasta 22 cifras",directa,"de",3**22,"más los desvíos",*nuevos)
    return directa,F(l-vieja,l)


def calcular(frente,anterior,otras,plazo):
    cuentas,altos,abiertos = frontera(frente)
    pagos = Counter()
    resto = F()
    for j,v in cuentas.items():
        primeros,potencial = posterior(j,plazo)
        resto += v*potencial
        for i,n in primeros.items():
            pagos[i] += n*v
    directa,base = verificar_clases(anterior,otras,pagos)
    cola = sum(F(v,3**i) for i,v in pagos.items() if i>22)
    total = altos+abiertos+cola+resto
    for nombre,valor in zip(("desvíos","incompletas","cifras posteriores","potencial","incertidumbre"),
                            (altos,abiertos,cola,resto,total)):
        print(nombre,decimal(valor))
    print("Cota de la incertidumbre",total.numerator,total.denominator)
    for i in (0,3):
        superior = 1-F(directa+i,3**22)
        inferior = superior-total
        assert F(95655,10**5)<inferior<superior<F(96517,10**5)
        assert inferior/base>F(99036,10**5)
        print("Primera fecha","45" if not i else "desde 46",decimal(inferior),decimal(superior))
        print("Tras el filtro previo",decimal(inferior/base),decimal(superior/base))


if __name__=="__main__":
    p = ArgumentParser(description=__doc__)
    for nombre in ("frente","anterior","otras"):
        p.add_argument("--"+nombre,type=Path,required=True)
    p.add_argument("--plazo",type=int,required=True)
    calcular(**vars(p.parse_args()))
