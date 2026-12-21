"""Cruce entero de las clases binarias de F4-218 con los filtros ternarios."""
from argparse import ArgumentParser
from collections import Counter
from csv import DictReader
from pathlib import Path


def leer(ruta):
    with ruta.open(encoding="utf-8") as f:
        return [{k: int(v) for k, v in fila.items()} for fila in DictReader(f)]


def dato(r):
    w = 0
    for _ in range(16):
        w += r % 2
        r = (3*r+1)//2 if r % 2 else r//2
    return w, r % 59049


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--evidencia", type=Path, required=True)
    parser.add_argument("--padres", type=Path, required=True)
    parser.add_argument("--cifras", type=int, required=True)
    op = parser.parse_args()
    e = op.evidencia
    bajas = {u["binario"]: u for u in leer(e/"extremosAltura.csv")}
    saldo = {u["binario"]: u for u in leer(e/"saldo34.csv")}
    bases = {u["padre"]: u for u in leer(e/"76.csv")}
    flags = {(u["peso16"], u["resto3"]): u["con_vecino"] for u in leer(e/"112.csv")}
    viejo = {u["padre"]: u["ganadas_binarias"] for u in leer(e/"111.csv")}
    tope = leer(e/"alturas.csv")[-1]
    clasifica = leer(e/"salidasAltura.csv")
    hacia = {(u["padre"], u["b"]): u for u in leer(e/"derecha.csv")}
    antes = {u["cifras"]: u for u in leer(e/"unionAltura.csv") if u["K"] == 10}
    assert 12 <= op.cifras <= 14 and tope["K"] == 10
    assert len(bajas) == 1360 and len(bases) == 6800 and len(viejo) == 5
    assert len(saldo) == 523 and set(saldo) <= set(bajas)
    assert sum(u["coincidencias"] for u in saldo.values()) == 433896
    assert all(0 <= u["previas34"] <= u["coincidencias"] for u in saldo.values())
    assert sum(u["admisibles"] for u in clasifica) == 4411356
    assert sum(u["cerrados"] for u in clasifica) == 706224
    assert max(u["fecha_maxima"] for u in clasifica) <= 429
    with op.padres.open(encoding="utf-8") as f:
        padres = [int(linea.split()[0]) for linea in f if linea.strip()]
    assert sorted(padres) == sorted(bases)
    assert Counter(r % 65536 for r in padres) == {c: 5 for c in bajas}
    anteriores = {}
    sin_par = {}
    actuales = {}
    for r in padres:
        c = r % 65536
        w, z = dato(r)
        u = bajas[c]
        assert (w, z) == (u["peso"], u["resto"])
        anterior = tope["restantes"] if w == 16 else flags[w, z % 3]
        anteriores[r] = anterior-viejo.get(r, 0)
        sin_par[r] = u["restantes"]
        actuales[r] = sin_par[r]-saldo.get(c, {}).get("nuevas", 0)
        assert 0 < actuales[r] <= sin_par[r] <= anterior
        assert actuales[r] <= anteriores[r]
    print("cifras,peor,abiertas,denominador,suma,ganadas_antes_de_pares,"
          "ganadas_por_pares,peor_x10a12,media_x10a12")
    for b in range(op.cifras+1):
        a = min(b, 12)
        Q = 3**b
        D = 2**373*Q
        nuevos = {}
        previa = intermedia = 0
        for r in padres:
            libres = (3**a-bases[r][f"hasta_{a}"])*3**(b-a)
            if r % 65536 == 65535:
                h = hacia[r, b]
                assert h["union"] == h["directas"]+h["derechas"]-h["ambas"]
                assert 0 <= Q-h["union"] <= libres
                libres = Q-h["union"]
            previa += libres*anteriores[r]
            intermedia += libres*sin_par[r]
            nuevos[r] = libres*actuales[r]
        peor = max(nuevos.values())
        padre = min(r for r in padres if nuevos[r] == peor)
        suma = sum(nuevos.values())
        assert previa == antes[b]["suma"] and D == antes[b]["denominador"]
        assert 0 < peor < antes[b]["abiertas"] and suma < intermedia < previa
        print(b, padre, peor, D, suma, previa-intermedia, intermedia-suma,
              -(-10**12*peor//D), -(-10**12*suma//(6800*D)), sep=",")


if __name__ == "__main__":
    main()
