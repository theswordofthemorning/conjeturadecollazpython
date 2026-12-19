"""Coberturas por fecha con el signo final 0 o 1 separado.

El cálculo corto se propaga letra por letra con enteros Python. En las fechas
largas se comprueba el producto de las dos tablas contra el avance GMP.
"""
from argparse import ArgumentParser
from collections import Counter
import csv
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path

from codigos import centro, Precios, Prueba

PADRES = 6800
MODULO = 589824
TRITS = 3**14


def leer(ruta):
    with ruta.open() as archivo:
        datos = csv.reader(archivo)
        next(datos)
        for fila in datos:
            yield tuple(map(int, fila))


def presentar(q):
    with localcontext() as contexto:
        contexto.prec = 23
        if 99 < q < 100:
            # Conservar el resto cuando es menor que la precisión ordinaria.
            orden = (Decimal((100-q).numerator) / Decimal((100-q).denominator)).adjusted()
            contexto.prec = max(23,5-orden)
        valor = Decimal(q.numerator) / Decimal(q.denominator)
        assert not (q < 100 and valor == 100)
        return str(valor)


def cuadro(censo, salida):
    etapas = ("tres", "centro4", "signo16", "lado30", "dos", "cuatro", "cinco", "siete")
    registros = list(leer(censo))
    assert len(registros) == len(set(r[0] for r in registros)) == PADRES
    assert sum(r[1] for r in registros) == 44665360
    assert sum(r[2] for r in registros) == 34575106
    assert all(len(r) == 11 and r[-1]>0 for r in registros)
    assert all(all(a>=b for a,b in zip(r[3:],r[4:])) for r in registros)
    den = (PADRES<<15)*TRITS
    with salida.open("w") as f:
        print("etapa,denominador,resto,nuevas,padres,fraccion_pct,piloto", file=f)
        for i, etapa in enumerate(etapas,3):
            resto = sum(r[i] for r in registros)
            ganan = sum(r[i] < r[i-1] for r in registros) if i>3 else ""
            nuevas = anterior-resto if i>3 else ""
            if i==3:
                assert den-resto == 2*387008078783928
            elif i==4:
                assert den-resto == 2*387021404936268
            piloto, = [r[i] for r in registros if r[0]==212383]
            print(etapa,den,resto,nuevas,ganan,presentar(100*Fraction(den-resto,den)),
                  piloto,sep=",",file=f)
            anterior = resto
    assert resto == 261167652556696
    assert all(r[-1]<r[4] for r in registros)
    return [r[0] for r in registros],resto


def viable(modelo, j, w, v):
    s = v%2
    return modelo.cargo[v] <= modelo.precio.umbral(j, w+s-1)


def marcha(modelo, tabla, inicial, fin):
    fila = Counter()
    for (w,c,s), n in tabla.items():
        if n and viable(modelo,inicial,w,2*c+s):
            fila[w,2*c+s] += n
    yield inicial,fila
    for j in range(inicial+1,fin+1):
        nueva = Counter()
        for (w,v), n in fila.items():
            for b,y in enumerate((modelo.par[v], modelo.impar[v])):
                u = w + v%2 + b - y%2
                if viable(modelo,j,u,y):
                    nueva[u,y] += n
        fila = nueva
        yield j,fila


def plazos(modelo, comparacion, tabla, ruta):
    base = {}
    billetes = None
    for j,fila in marcha(modelo, comparacion, 16, 128):
        base[j] = sum(fila.values())
        if j==30:
            billetes = fila
    progreso = {}
    with ruta.open("w") as f:
        print("j,denominador,sin_marcas,resto,nuevo_pct_en_padres,nuevo_pct_global", file=f)
        for j,fila in marcha(modelo,tabla,30,128):
            if j==30:
                assert all(n <= billetes[w,v]*TRITS for (w,v),n in fila.items())
            n = sum(fila.values())
            den = (PADRES << (j-15))*TRITS
            assert 0 < n < base[j]*TRITS
            if j>30:
                assert n <= 2*progreso[j-1]
            print(j,den,base[j]*TRITS,n,presentar(100-100*Fraction(n,den)),
                  presentar(100-100*Fraction(n*PADRES,den*MODULO)),sep=",", file=f)
            progreso[j] = n
    primera = next(j for j,n in progreso.items() if 1000*n < (MODULO << (j-15))*TRITS)
    sin_marcas = next(j for j,n in base.items() if 1000*n < (MODULO << (j-15)))
    print("Primer plazo con resto global inferior a 1/1000 desde 30",primera)
    print("Sin marcas de los cortes 16 y 30",sin_marcas)
    return progreso



def cruzar(op):
    op.salida.mkdir(parents=True, exist_ok=True)
    padres, resto = cuadro(op.censo, op.salida/"etapas.csv")
    tabla = {(w,c,s): n for w,c,s,n in leer(op.perfil)}
    assert len(tabla) == 11664 and sum(tabla.values())==resto
    comparacion = Counter()
    for r in padres:
        w, x = centro(r)
        for s in (0,1):
            comparacion[w,x%729,s] += 1
    modelo = Prueba(Precios(7),6)
    avance = dict(leer(op.directorio/"avance.csv"))
    corto = plazos(modelo,comparacion,tabla,op.salida/"plazos.csv")
    with (op.salida/"lectura.csv").open("w") as f:
        print("h,denominador,sin_marcas,resto,pendiente_global,cubierto_pct_en_padres,"
              "cubierto_pct_global",file=f)
        for h in op.fechas:
            def cantidad(j, perfil):
                filas = {(w,c):(a,b) for w,c,a,b
                         in leer(op.directorio/f"laterales-{h}-6-{j}.csv")}
                assert len(filas) == 486 * (12 if j==30 else 6)
                assert all(0 <= n <= 1<<(h-j) for p in filas.values() for n in p)
                return sum(n*filas[w,c][s] for (w,c,s),n in perfil.items())

            directo = cantidad(30,tabla)
            previo = cantidad(16,comparacion)*TRITS
            assert directo == avance[h] and 0 < directo < previo
            if h in corto:
                assert corto[h] == directo
            den = (PADRES << (h-15))*TRITS
            cola = Fraction(directo*PADRES,den*MODULO)
            print(h,den,previo,directo,presentar(cola),presentar(100-100*Fraction(directo,den)),
                  presentar(100-100*cola),sep=",",file=f)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--censo",type=Path,required=True)
    parser.add_argument("--perfil",type=Path,required=True)
    parser.add_argument("--directorio",type=Path,required=True)
    parser.add_argument("--salida",type=Path,required=True)
    parser.add_argument("--fechas",nargs="+",type=int,required=True)
    cruzar(parser.parse_args())
