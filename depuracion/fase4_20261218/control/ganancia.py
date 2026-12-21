"""Intersección de las 45 progresiones con el resto de la prueba lateral de fase 3."""
from argparse import ArgumentParser
from collections import Counter
import csv
from fractions import Fraction
from pathlib import Path
import sys

AQUI = Path(__file__).resolve().parent
CRUCE = AQUI.parents[1]/"zorro20261213"/"cruce20261218"
sys.path.insert(0, str(CRUCE/"control"))
from codigos import Prueba, Precios
from resumen import viable, presentar, marcha


def filas(archivo):
    with archivo.open(encoding="utf-8") as datos:
        for registro in csv.DictReader(datos):
            yield {k: int(v) for k, v in registro.items() if v.isdigit()}


def camino(r, k):
    p = 8**(k+2)
    x = (177147*r+223259)//65536
    t = ((p//4-50-9*x)*pow(3**15, -1, p))%p
    n = r+589824*t
    sitios = [(0, n)]
    for j in range(22+3*k):
        w, x = sitios[-1]
        sitios.append((w+x%2, x//2 if x%2 == 0 else (3*x+1)//2))
    assert sitios[-1][0] == 14+2*k and sitios[-1][1]%3 == 2
    return sitios


def signos(modelo, sitios, final):
    w, x = sitios[-1]
    s = final
    pasa = viable(modelo, len(sitios)-1, w, 2*(x%729)+s)
    for j in range(len(sitios)-2, 29, -1):
        v, n = sitios[j]
        u = n%2 if n%3 == 1 else s
        i = 2*(n%729)+u
        salto = w+s-v-u
        assert salto in (0, 1) and v+n%2 == w
        assert (modelo.par[i], modelo.impar[i])[salto] == 2*(x%729)+s
        s, x, w = u, n, v
        pasa &= viable(modelo, j, v, i)
    return s, pasa


def estados(modelo, fuente):
    datos = list(filas(fuente))
    assert len(datos) == len(set((f['r'], f['k']) for f in datos)) == 45
    resultado = {}
    for fila in datos:
        k, r = fila["k"], fila["r"]
        if k < 3:
            assert fila["sin_f2"] == fila["libres"] == 0
            continue
        sitios = camino(r, k)
        w, x = sitios[-1]
        for final in (0, 1):
            s, pasa = signos(modelo, sitios, final)
            masa = fila["signo"+str(s)]
            assert 2*masa == fila["libres"]
            resultado[r, k, final] = w, x%729, final, masa if pasa else 0
    return resultado


def calcular(fuente, fin, detalle):
    modelo = Prueba(Precios(7), 6)
    ramas = estados(modelo, fuente)
    base = {fila["j"]: fila for fila in filas(CRUCE/"evidencia"/"plazos.csv")}
    altas = {}
    with detalle.open("w", encoding="utf-8") as f:
        print("r,k,salida,w,c,masa_en_su_fecha", file=f)
        for (r, k, s), (w, c, u, v) in ramas.items():
            print(r, k, s, w, c, v, sep=",", file=f)
            if v:
                altas.setdefault(22+3*k, Counter())[w, c, u] += v
    ganancia = Counter()
    for j, inicio in altas.items():
        for h, tabla in marcha(modelo, inicio, j, fin):
            ganancia[h] += sum(tabla.values())
    print("H,denominador,resto_previo,nuevas,resto_con_nueve,cubierto_pct_global")
    for h in range(46, fin+1):
        den = 6800*2**(h-15)*3**14
        previo = base[h]["resto"]
        assert den == base[h]["denominador"] and 0 <= ganancia[h] <= previo
        resto = previo-ganancia[h]
        global_pct = 100-100*Fraction(resto*6800, den*589824)
        print(h, den, previo, ganancia[h], resto, presentar(global_pct), sep=",")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--cortes", required=True, type=Path)
    p.add_argument("--detalle", required=True, type=Path)
    p.add_argument("--fin", required=True, type=int, choices=range(46, 129))
    op = p.parse_args()
    calcular(op.cortes, op.fin, op.detalle)
