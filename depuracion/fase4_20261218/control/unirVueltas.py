"""Cobertura por padre a 373 bits. Conserva separadas la media y el mínimo."""
from argparse import ArgumentParser
from collections import Counter
from csv import DictReader
from pathlib import Path


def leer(archivo):
    with archivo.open(encoding="utf-8") as f:
        return [{k: int(x) for k, x in fila.items()} for fila in DictReader(f)]


def porcentajes(n, d):
    return (d-n)*10**14//d


def combinar(e, saldo, padres):
    v = leer(saldo)
    assert len(v) == 5 and {a["e"] for a in v} == {0, 1, 3, 5, 7}
    assert sum(a["prefijos"] for a in v) == 5162173
    assert all(0 < a["ganadas"] <= a["clases68"]*2**321 for a in v)
    ganadas = sum(a["ganadas"] for a in v)
    bajas = {t["binario"]: t["restantes"] for t in leer(e/"extremosAltura.csv")}
    pares = {t["binario"]: t["nuevas"] for t in leer(e/"saldo34.csv")}
    capitulos = {r: bajas[r % 65536]-pares.get(r % 65536, 0) for r in padres}
    nuevas = {r: ganadas if r % 65536 == 65535 else 0 for r in padres}
    largas = {r for r in padres if nuevas[r]}
    assert largas == {65535, 262143, 327679, 458751, 524287}
    viejas = {i["cifras"]: i for i in leer(e/"unionCierre.csv")}
    directas = {i["padre"]: i for i in leer(e/"76.csv")}
    derechas = {(i["padre"], i["b"]): i["union"] for i in leer(e/"derecha.csv")}
    assert len(padres) == len(capitulos) == 6800 and set(capitulos) == set(directas)
    print("cifras,peor,abiertas,denominador,suma,ganadas_peor,ganadas_total,"
          "cobertura_x10a12,media_x10a12,padres_con_resto")
    for b in range(15):
        a = min(12, b)
        u = 3**b
        d = 2**373*u
        viejo = viejas[b]
        libres = {r: u-directas[r][f"hasta_{a}"]*3**(b-a) for r in padres}
        for r in largas:
            libres[r] = u-derechas[r, b]
        assert all(0 < libres[r] <= u for r in padres)
        anterior = {r: capitulos[r]*libres[r] for r in padres}
        assert (d, max(anterior.values()), sum(anterior.values())) == (
            viejo["denominador"], viejo["abiertas"], viejo["suma"])
        resto = {r: (capitulos[r]-nuevas[r])*libres[r] for r in padres}
        hist = Counter(0 < resto[r] < anterior[r] for r in padres)
        assert hist[True] == 5 and all(0 < resto[r] <= anterior[r] for r in padres)
        peor = max(resto.values())
        r = min(i for i in padres if resto[i] == peor)
        assert r == viejo["peor"] and peor < viejo["abiertas"]
        total = sum(resto.values())
        assert viejo["suma"]-total == ganadas*sum(libres[i] for i in largas)
        print(b, r, peor, d, total, viejo["abiertas"]-peor, viejo["suma"]-total,
              porcentajes(peor, d), porcentajes(total, d*6800),
              sum(x > 0 for x in resto.values()), sep=",")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--evidencia", required=True, type=Path)
    p.add_argument("--saldo", required=True, type=Path)
    p.add_argument("--padres", required=True, type=Path)
    args = p.parse_args()
    lista = [int(x.split()[0]) for x in args.padres.read_text(encoding="utf-8").splitlines()]
    combinar(args.evidencia, args.saldo, lista)
