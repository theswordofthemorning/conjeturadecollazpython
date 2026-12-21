"""Cruce con los 373 bits. Segunda vía por bloques de operaciones inversas."""
from argparse import ArgumentParser
from collections import Counter
from csv import DictReader, reader
from fractions import Fraction
from pathlib import Path
import sys


def valores(padre):
    n = padre
    w = 0
    for _ in range(16):
        if n%2:
            n = 3*n+1
            w += 1
        n //= 2
    return n,w


def inversiones(r, cifras, inspeccion=False):
    # Al quitar una sucesión de pares y luego un impar, el término
    # independiente de la expresión 2^k Y - b se actualiza de una vez.
    y,w = valores(r)
    v_max = w+2+cifras
    k_max = 16+(3**(2+cifras)).bit_length()-1
    pot = [3**i for i in range(v_max+1)]
    inv = [pow(2**k,-1,pot[-1]) for k in range(k_max+1)]
    coef = pot[w+2]
    rangos = [set() for _ in range(cifras+1)]
    # Si faltan i impares por invertir, olvidar todos los pares
    # adicionales da la prueba más exigente para la poda.
    def visita(k,v,b):
        if v == v_max:
            return
        i = v+1
        a = max(0,i-(w+2))
        tope = k_max-(v_max-i)
        limite = 16+(pot[i].bit_length()-1)
        # El límite exacto usa la pendiente, sin logaritmos.
        c = pot[i]
        j = k+1
        offset = b*2+pot[v]
        while j <= tope:
            d = (offset*inv[j]-y)%c
            if d%coef==0:
                t = d//coef
                if j<=limite and (1<<j)*pot[w] <= 65536*c:
                    m,resto = divmod(((y+coef*t)<<j)-offset,c)
                    assert resto==0 and m>0
                    n = r+589824*t
                    if m<n:
                        rangos[a].add(t)
                        if inspeccion:
                            z = m
                            impares = 0
                            for _ in range(j):
                                impares += z%2
                                z = (3*z+1)//2 if z%2 else z//2
                            assert z==y+coef*t and impares==i
                            assert (1<<j)*pot[w+2+a-i] <= 589824*pot[a]
                        j += 1
                        offset = 2*offset-pot[v]
                        continue
                visita(j,i,offset)
            j += 1
            offset = 2*offset-pot[v]

    visita(0,0,0)
    # Un cilindro más fino cubierto por otro anterior no suma dos veces.
    previos = []
    acumulados = []
    suma = 0
    for a,actual in enumerate(rangos):
        suma *= 3
        if actual:
            nuevos = {t for t in actual if not any(t%mod in grupo for mod,grupo in previos)}
            suma += len(nuevos)
            previos.append((pot[a],nuevos))
        acumulados.append(suma)
    return acumulados


def contraste(op):
    padres = [int(fila.split()[0]) for fila in op.padres.read_text().splitlines()]
    assert len(padres)==6800==len(set(padres))
    lista = []
    with op.tabla.open() as f:
        filas = reader(f)
        assert next(filas) == ["padre"]+[f"hasta_{a}" for a in range(op.cifras+1)]
        for i,(r,fila) in enumerate(zip(padres,filas,strict=True),1):
            x,*declara = map(int,fila)
            assert x==r
            control = inversiones(x,op.cifras,x in [27,212383,65535,360447,68347,262143])
            assert declara==control,(r,declara,control)
            lista.append((x,control))
            if i%200 == 0:
                print(i,len(padres),file=sys.stderr,flush=True)
    return lista


def informe(lista, archivo):
    with archivo.open() as a:
        filas = list(DictReader(a))
    cantidades = {(int(d["peso16"]),int(d["resto3"])):int(d["conservadas"]) for d in filas}
    padres = Counter()
    cuenta = []
    for x,F in lista:
        y,w = valores(x)
        clave = w,y%3
        padres[clave] += 1
        cuenta.append((x,F,cantidades[clave]))
    assert all(padres[int(d["peso16"]),int(d["resto3"])]==int(d["padres"]) for d in filas)
    assert all(int(d["total_por_padre"])==2**373 for d in filas)
    print("trits,modulo,cantidad_padres,minimo,maximo,total_nuevo,resto_mayor,padre_mayor,resto_total,total_clases_padre")
    for a in range(len(cuenta[0][1])):
        resto,xmax = max((c*(3**a-f[a]),x) for x,f,c in cuenta)
        suma = sum(c*(3**a-f[a]) for x,f,c in cuenta)
        n = [f[a] for x,f,c in cuenta]
        print(a,3**a,len(n)-n.count(0),min(n),max(n),sum(n),resto,xmax,suma,2**373*3**a,sep=",")
    m = 3**a
    assert Fraction(resto,2**373*m)<Fraction(1,10**6)
    print("peor por millón",float(Fraction(resto*10**6,2**373*m)),file=sys.stderr)
    print("global por millón",float(Fraction(suma*10**6,6800*2**373*m)),file=sys.stderr)


if __name__=="__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--padres",required=True,type=Path)
    p.add_argument("--tabla",required=True,type=Path)
    p.add_argument("--casillas",required=True,type=Path)
    p.add_argument("--cifras",required=True,type=int)
    op = p.parse_args()
    assert 0<=op.cifras<=12
    informe(contraste(op),op.casillas)
