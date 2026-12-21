"""Codex B · revisión de F4-224, 241, 252, 255, 258 y 259. Sólo hace lecturas."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from csv import DictReader
from decimal import Decimal, getcontext
from pathlib import Path

MODULO = 589824
BITS = 373
DEN = 2**BITS
getcontext().prec = 35


def leer(archivo):
    with archivo.open(encoding="utf-8", newline="") as fichero:
        for fila in DictReader(fichero):
            yield {k: int(v) for k, v in fila.items()}


def paso(x):
    return (3*x+1)//2 if x % 2 else x//2


def perfil(x, n):
    w = 0
    for _ in range(n):
        w += x % 2
        x = paso(x)
    return x, w


def verifica_minimo(f):
    # Se coteja la trayectoria con los valores de la tabla. La exclusión de
    # todos los t menores sigue siendo la de F4-224.
    x = f["padre"] + MODULO*f["t"]
    assert x == f["origen"]
    z, w = perfil(x, 16)
    pendiente = False
    for j in range(16, f["rechazo"]):
        assert 7863*w > 4961*j
        pendiente |= 7863*(w-1) <= 4961*j
        if z % 3 == 1:
            if pendiente and not z % 2:
                assert j+1 == f["rechazo"]
                break
            pendiente = False
        w += z % 2
        z = paso(z)
    else:
        assert 7863*w <= 4961*f["rechazo"]
    z = x
    for _ in range(f["primer_descenso"]):
        assert z >= x
        z = paso(z)
    assert z == f["menor"] < x


def por_mil_millones(a, d=DEN):
    return f"{Decimal(a)*10**9/d:.6f}"


def cotejar(tabla, archivo):
    p = next(leer(archivo))
    assert p["cifras"] == 0 and p["denominador"] == DEN
    assert sum(tabla.values()) == p["suma"]
    assert max(tabla.values()) == p["abiertas"]
    assert min(r for r in tabla if tabla[r] == p["abiertas"]) == p["peor"]
    assert len(tabla) == p["padres_con_resto"] == 6800 and min(tabla.values()) > 0


def saldos(e, padres):
    # En b=0 sirve la columna libre de F4-241. Se comprueba cada enlace
    # por el máximo y por la suma de la unión publicada a esa altura.
    por_cabecera = {f["binario"]: f["libre"] for f in leer(e/"ramas/13/ramasBinarias.csv")}
    assert len(por_cabecera) == 1360
    tabla = {r: por_cabecera[r % 65536] for r in padres}
    cotejar(tabla, e/"ramas/13/unionRamas.csv")
    cinco = {}
    for cambio, union in [("saldoIntervalo.csv", "unionIntervalo.csv"),
                          ("corte34/corte.csv", "corte34/union.csv"),
                          ("racha/saldoRacha.csv", "racha/unionRacha.csv")]:
        for f in leer(e/cambio):
            r = f["padre"]
            if f["nivel"] == 0:
                if "antes" in f:
                    assert tabla[r] == f["antes"]
                tabla[r] -= f["descuento"]
                if "despues" in f:
                    assert tabla[r] == f["despues"]
            if f["nivel"] == 14:
                if "despues" in f:
                    cinco[r] = f["despues"]
                elif r in cinco:
                    cinco[r] -= f["descuento"]
        cotejar(tabla, e/union)
    assert set(cinco) == {r for r in padres if r % 65536 == 65535}
    tope = list(leer(e/"racha/unionRacha.csv"))[-1]
    assert tope["cifras"] == 14 and tope["denominador"] == DEN*3**14
    assert max(cinco.values()) == tope["abiertas"] == cinco[tope["peor"]]
    return tabla, cinco


def compara(e, padres, minimos):
    tabla, cinco = saldos(e, padres)
    pruebas = {f["padre"]: f for f in leer(e/"racha/perfilRacha.csv")}
    assert set(pruebas) == padres
    pesos = {r: perfil(r, 16)[1] for r in padres}
    duros = {r for r in padres if tabla[r]*10**7 >= DEN}
    assert duros == {r for r in padres if pesos[r] >= 14}
    print("Binario bajo la meta, padres y cabeceras", len(duros), len({r % 65536 for r in duros}))
    print("Empate binario", sorted(r for r in padres if tabla[r] == max(tabla.values())))
    print("Peso / padres / mínimo y máximo abiertos por mil millones / cierres b=0 y b=14 / máxima espera en bits")
    for w in sorted(set(pesos.values())):
        grupo = [r for r in padres if pesos[r] == w]
        cuentas = [tabla[r] for r in grupo]
        print(w, len(grupo), por_mil_millones(min(cuentas)), por_mil_millones(max(cuentas)),
              *(sum(pruebas[r]["finito"] <= b for r in grupo) for b in [0, 14]),
              max(minimos[r]["rechazo"] - 16 - BITS for r in grupo))
    for b in [0, 14]:
        vivos = [r for r in duros if pruebas[r]["finito"] > b]
        etiquetas = Counter()
        for r in vivos:
            f = pruebas[r]
            assert f["D"] > b and max(f["L"], f["R"]) > b
            etiquetas["L" if f["L"] <= b else "R" if f["R"] <= b else "ninguno"] += 1
        print("Sobre los 460, b, cierres, sin cierre, pases a fecha 389", b, len(duros)-len(vivos), len(vivos), etiquetas)
        print("Sólo R", sorted(r for r in vivos if pruebas[r]["R"] <= b))
    print("Cinco de peso 16 / abiertas mixtas por mil millones / primer nivel D,L,R (15=ausente) / espera en bits")
    for r in sorted(cinco):
        print(r, por_mil_millones(cinco[r], DEN*3**14),
              *(pruebas[r][c] for c in "DLR"), minimos[r]["rechazo"]-16-BITS)


def pares(e, minimos):
    # Quitar a x+1 su potencia de dos. Contrastar agrupación y búsqueda
    # directa por multiplicación. Cada par se mira una sola vez.
    indice = {f["origen"]: r for r, f in minimos.items()}
    grupos = defaultdict(list)
    for x in sorted(indice):
        grupos[(x+1)//((x+1) & -(x+1))].append(x)
    pares = {(x, y) for g in grupos.values() for x in g for y in g if x > y}
    dobles = set()
    maximo = max(indice)
    for y in indice:
        x = 2*y+1
        while x <= maximo:
            if x in indice:
                dobles.add((x, y))
            x = 2*x+1
    assert len(indice) == 6800 and pares == dobles
    antes = {f["padre"]: f for f in leer(e/"visitas49.csv")}
    print("Padre mayor / padre menor / d / fecha / peso / bits bajo el padre mayor")
    for x, y in sorted(pares):
        d = ((x+1)//(y+1)).bit_length()-1
        assert x+1 == 2**d*(y+1)
        j = next(j for j in range(d, 35) if perfil(x, j) == perfil(y, j-d))
        assert perfil(x, j) == perfil(x-1, j) == perfil(x+1-2**d, j)
        f = antes[indice[x]]
        assert f["t"] == minimos[indice[x]]["t"] and f["antes0"] == f["antes14"] == 1
        print(indice[x], indice[y], d, j, perfil(x, j)[1], j-16)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("lab", type=Path, help="raíz del laboratorio o de una copia local")
    ruta = p.parse_args().lab / "depuracion"
    e = ruta / "fase4_20261218/evidencia"
    padres = {int(l.split()[0]) for l in (ruta/"zorro20261213/padres_tres_20261215.txt").read_text().splitlines() if l.strip()}
    minimos = {f["padre"]: f for f in leer(e/"minimos373.csv")}
    assert set(minimos) == padres
    for f in minimos.values():
        verifica_minimo(f)
    print("Fechas de rechazo y primer descenso cotejadas", len(minimos))
    compara(e, padres, minimos)
    pares(e, minimos)


if __name__ == "__main__":
    main()
