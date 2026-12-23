"""Intervalos de las hojas inferiores a 1024.

Para cada hoja se calcula la fecha más temprana de un encuentro
con otra menor (o de una repetición), a relojes libres e iguales.
Se contrasta con los dos filtros aplicados a cada plazo.
"""
import csv
from fractions import Fraction
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parents[1]


def T(x):
    return x//2 if x%2 == 0 else (3*x+1)//2


def camino(q,d):
    a = [q]
    for _ in range(d):
        a.append(T(a[-1]))
    return a


def exige(h, mensaje):
    if not h:
        raise ValueError(mensaje)


def intervalos(N=1024, d=150):
    rutas = {q:camino(q,d) for q in range(3,N,6)}
    sincronas = {}
    libres = {}
    salida = {}
    for q,a in rutas.items():
        h = next(i for i,x in enumerate(a) if x <= 2)
        u = min([(h,0,a[h])]+[(i,sincronas[i,x],x) for i,x in enumerate(a[:h])
                              if (i,x) in sincronas])
        v = (h,0,h,h,a[h])
        vistos = {}
        for i,x in enumerate(a[:h]):
            if x in libres:
                j,p = libres[x]
                v = min(v,(max(i,j),p,i,j,x))
            if x in vistos:
                v = min(v,(i,q,i,vistos[x],x))
            vistos.setdefault(x,i)
        for i,x in enumerate(a):
            sincronas.setdefault((i,x),q)
            libres[x] = min((i,q),libres.get(x,(d+1,q)))
        exige(v[0] <= u[0], "Un cruce simultáneo también es libre")
        salida[q] = (v[0],u[0],h,v,u)

    with (BASE/"evidencia/CodexBIgualdadV.csv").open(encoding="utf8") as f:
        filas = [r for r in csv.DictReader(f) if r["modo"]=="fijo"]
    for paso in range(d+1):
        destinos = set()
        sitios = set()
        S = Fraction(0)
        W = Fraction(0)
        for q,a in rutas.items():
            b = a[:paso+1]
            activos = b[-1]>2
            top = activos and b[-1] not in destinos
            sola = activos and sitios.isdisjoint(b) and len(set(b)) == len(b)
            destinos.add(b[-1])
            sitios.update(b)
            i,j = salida[q][:2]
            exige(top==(paso<j) and sola==(paso<i), "Fallan los filtros")
            exige((top and not sola)==(i<=paso<j), "Marca errónea")
            if top:
                W += Fraction(3,3*q+1)
            if sola:
                S += Fraction(3,3*q+1)
        r = filas[paso]
        exige(int(r["d"])==paso and int(r["N_excluido"])==N,"Cortes distintos")
        exige((W*10**12)//1 == int(r["piso_1e12_reloj"]), "Primeros distintos")
        exige((S*10**12)//1 <= int(r["piso_1e12_disjuntas"]), "Exceso sobre el óptimo")
    return salida


def principal():
    w = csv.writer(sys.stdout,lineterminator="\n")
    w.writerow(["q","entrada","salida_excluida","largo","llegada_a_1_o_2",
                "origen_entrada","fecha_q","fecha_otro","sitio_entrada",
                "origen_salida","sitio_salida"])
    for q,(a,b,h,v,u) in intervalos().items():
        w.writerow([q,a,b,b-a,h,*v[1:],u[1],u[2]])


if __name__ == "__main__":
    principal()

