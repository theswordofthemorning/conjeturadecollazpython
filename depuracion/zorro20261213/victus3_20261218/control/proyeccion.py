"""Transferir de 14 a más cifras en el paso 16, manteniendo 14 en el paso 30."""
from argparse import ArgumentParser
from array import array
from collections import Counter
import csv
from fractions import Fraction
from pathlib import Path
import sys

from combinar30 import cargar, construye, decimal, estado, leer_coeficientes
from contraste30 import contar, tres


def capas(valores, maximo):
    # La celda b de cada plano conserva el bit elegido de valores[b].
    capacidad=(len(valores)+7)//8
    datos=[bytearray(capacidad) for _ in range(maximo.bit_length())]
    for j,v in enumerate(valores):
        assert 0<=v<=maximo
        pos=j//8
        b=1<<(j%8)
        while v:
            datos[(v&-v).bit_length()-1][pos] |= b
            v &= v-1
    return [int.from_bytes(t,"little") for t in datos]


def proyectar(anterior, resumen, q, pesos, salida):
    datos=array("I")
    assert datos.itemsize==4
    datos.frombytes(pesos.read_bytes())
    if sys.byteorder!="little":
        datos.byteswap()
    assert len(datos)==3**14
    mayor=3**(q-14)
    with resumen.open() as f:
        d=next(fila for fila in csv.DictReader(f) if int(fila['padre'])==212383 and int(fila['q'])==q)
    total=int(d['vivos'])
    assert sum(datos)==total
    c,i,b=list(tres(0,16,14))[-1]
    todo=(1<<3**14)-1
    base=todo^(c|(i&b))
    assert base.bit_count()==3791597
    planos=capas(datos,mayor)
    assert contar(base,planos)==total
    print("Ampliación en 16 de 14 a",q,"cifras. Paso 30 con 14 cifras")
    print("Total",total,"de",3**q,"tramos con caídas nuevas",sum(0<x<mayor for x in datos))
    print("Ganancia relativa en 16",decimal(1-Fraction(total,3791597*mayor)))
    antes=cargar(anterior)
    aciertos=[0]*5
    with salida.open("w") as f:
        print("a,w,centro,doble,izquierdo,derecho,libre",file=f)
        for a,filas in antes.items():
            c,i,b=list(tres(a,30,14))[-1]
            assert (todo^base)&~(c|(i&b))==0
            sitios=[c,(i&b)&~c,i&~(c|b),b&~(c|i),todo&~(c|i|b)]
            _,w,*previa=filas[14]
            assert [(x&base).bit_count() for x in sitios]==previa
            ahora=[contar(x,planos) for x in sitios]
            assert sum(ahora)==total and all(y<=x*mayor for x,y in zip(previa,ahora))
            print(a,w,*ahora,sep=",",file=f)
            for k,v in enumerate(ahora):
                aciertos[k]+=v
    print("Centro doble izquierdo derecho libre",*aciertos)


def combinar(tabla,anterior,q,directorio,referencia,salida):
    antes=cargar(anterior)
    with tabla.open() as f:
        filas=csv.reader(f)
        next(filas)
        datos={int(a):tuple(map(int,v)) for a,*v in filas}
    assert datos.keys()==antes.keys()
    with referencia.open() as f:
        ref={(int(r["h"]),int(r["d"])):Fraction(int(r["nuevo_num"]),int(r["nuevo_den"]))
             for r in csv.DictReader(f) if r["q"]=="14"}
    resultados=[]
    for (h,d),r in ref.items():
        _,_,_,_,barrera=construye(30,d)
        coef=leer_coeficientes(directorio/f"coef-{h}-{d}.csv",h,d)
        suma=0
        viejo=0
        cambios=0
        for a,(w,ce,dob,iz,de,lib) in datos.items():
            clave=estado(a,d,barrera)
            if clave is None:
                continue
            assert clave[0]==w
            total,i,b=coef[clave]
            u,v,z=antes[a][14][-3:]
            x=total*z+i*u+b*v
            y=total*lib+i*iz+b*de
            assert y<=x*3**(q-14)
            cambios+=int(y<x*3**(q-14))
            viejo+=x
            suma+=y
        assert r==Fraction(viejo,3**14*2**(h-15))
        nuevo=Fraction(suma,3**q*2**(h-15))
        assert 0<nuevo<r<1
        print("H",h,"D",d,"antes",decimal(r),"ahora",decimal(nuevo),"reducción",decimal(1-nuevo/r),"ramas",cambios)
        resultados.append((h,d,q,r.numerator,r.denominator,nuevo.numerator,nuevo.denominator,cambios))
    with salida.open("w",newline="") as f:
        escritor=csv.writer(f,lineterminator="\n")
        escritor.writerow(["H","D","q","antes_num","antes_den","ahora_num","ahora_den","ramas"])
        escritor.writerows(resultados)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("No desactivar las comprobaciones")
    p=ArgumentParser()
    p.add_argument("--q",type=int,required=True)
    p.add_argument("--anterior",type=Path,required=True)
    p.add_argument("--salida",type=Path,required=True)
    sub=p.add_subparsers(dest="modo",required=True)
    for modo,campos in [("proyectar",("resumen","pesos")),("combinar",("tabla","directorio","referencia"))]:
        p2=sub.add_parser(modo)
        for nombre in campos:
            p2.add_argument("--"+nombre,type=Path,required=True)
    op=vars(p.parse_args())
    modo=op.pop("modo")
    if modo=="proyectar":
        proyectar(**op)
    else:
        combinar(**op)
