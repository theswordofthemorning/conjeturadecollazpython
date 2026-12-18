"""Cotejar la red corta y, si se generaron, los 39 cortes por padre."""
from argparse import ArgumentParser
from itertools import groupby
from pathlib import Path
import csv
import re


def filas(ruta):
    with ruta.open() as archivo:
        for fila in csv.DictReader(archivo):
            yield {clave:int(valor) for clave,valor in fila.items()}


def cobertura(laboratorio, directorio):
    referencia = (laboratorio/"evidencia_red_base.txt").read_text().splitlines()[:18]
    numeros = [list(map(int,re.findall(r"\d+",linea))) for linea in referencia]
    assert len(numeros)==18
    with (directorio/"cob58.csv").open() as archivo:
        datos = list(csv.reader(archivo))
    for i in range(9):
        assert datos[i][0]=="tabla" and list(map(int,datos[i][1:]))==numeros[i]
        h,j,faltan,total,alto = numeros[9+i]
        assert h==58 and j==8+i and total==2*3**(12+j)
        assert datos[i+9][0]=="falta" and list(map(int,datos[i+9][1:5]))==[j,total,faltan,alto]
    for j in (14,15,16):
        faltantes = [int(a[2]) for a in datos[18:] if int(a[1])==j]
        assert [len(faltantes),max(faltantes,default=0),sum(faltantes)]==list(map(int,datos[j+1][3:]))
    assert int(datos[17][3])==0
    print("Comprobados los nueve presupuestos de cobertura.")


def resumenes(restos, directorio):
    def clave(fila):
        return fila["N"],fila["M"]

    totales = {clave(f):f for f in filas(directorio/"M.csv")}
    assert len(totales)==39
    cantidad = 0
    for (n,m), grupo in groupby(filas(directorio/"6800.csv"),key=clave):
        resumen = totales.pop((n,m))
        datos = list(grupo)
        assert [x["resto"] for x in datos]==restos
        assert all(x["indice"]==i+1 for i,x in enumerate(datos))
        for campo in ("comp","votos","comp_g","votos_g","votos_log","votos_ge2"):
            assert sum(x[campo] for x in datos)==resumen["padres_"+campo]
            assert datos[2452][campo]==resumen["piloto_"+campo]
        assert resumen["todas_votos"]==n and resumen["ext_votos"]+resumen["base"]==n
        cantidad += len(datos)
    assert not totales and cantidad==265200
    print(cantidad,"filas por padre cotejadas con 39 resúmenes.")


def camino(y,n):
    valores = [y]
    for _ in range(n):
        y = (3*y+1 if y%2 else y)//2
        valores.append(y)
    return valores


def corta(archivo):
    datos = list(filas(archivo))
    assert [b["N"] for b in datos]==[2**j for j in range(7,25)]
    assert all(b["L"]==59 and b["todas_votos"]==b["N"] for b in datos)
    c = next(b for b in datos if b["N"]==2**20)
    assert (c["pend_max"],c["pend_min_de_max"],c["pend_comp"],c["pend_votos"])==(2,8670,7380,7381)
    a,b = 8670,911361
    for t in (a,b):
        assert camino(212383+589824*t,16)[-1]==574085+1594323*t
    u = camino(574085+1594323*a,167)
    v = camino(574085+1594323*b,59)
    n = 212383+589824*a
    assert v[24]==n==5113986463 and v[40]==u[0]
    assert min(min(y,(2*y-1)//3 if y%3==2 else y) for y in u[:60]+v)==n
    assert u[74]==6485918447==camino(4323945631,1)[-1] and 0<4323945631<n
    assert u[167]==3084712270<n<=min(u[:167])
    print("Comprobados 18 cortes de G59 y la pareja 8670 y 911361.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Se requieren los controles de assert")
    p = ArgumentParser(description=__doc__)
    p.add_argument("--directorio",type=Path,help="Directorio de las tablas regeneradas por el modo redes")
    args = p.parse_args()
    raiz = Path(__file__).resolve().parents[1]
    padres = raiz.parent/"padres_tres_20261215.txt"
    restos = [int(linea.split()[0]) for linea in padres.read_text().splitlines()]
    assert sorted(set(restos))==restos and len(restos)==6800 and restos[2452]==212383
    if args.directorio is not None:
        cobertura(raiz.parent,args.directorio)
        resumenes(restos,args.directorio)
    corta((args.directorio or raiz/"evidencia")/"G59_extendido.csv")
