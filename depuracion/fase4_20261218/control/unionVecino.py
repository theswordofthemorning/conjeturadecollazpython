"""Unión sin duplicados de F4-76, F4-111 y F4-112 en los padres originales."""
from argparse import ArgumentParser
from collections import Counter
from csv import DictReader
from pathlib import Path


def tabla(e, nombre):
    with (e/nombre).open(encoding="utf-8") as entrada:
        return [{k: int(v) for k, v in r.items()} for r in DictReader(entrada)]


def clasificar(r):
    w = 0
    for _ in range(16):
        w += r % 2
        r = (3*r+1)//2 if r % 2 else r//2
    return w, r % 3


def verificar(e):
    anchos = {r["padre"]: r for r in tabla(e, "76.csv")}
    firmas = {(u["peso16"], u["resto3"]): u for u in tabla(e, "112.csv")}
    extra = {u["padre"]: u for u in tabla(e, "111.csv")}
    assert len(anchos) == 6800 and len(extra) == 5 and len(firmas) == 34
    grupos = {r: clasificar(r) for r in anchos}
    assert Counter(grupos.values()) == {(u["peso16"], u["resto3"]): u["padres"]
                                       for u in tabla(e, "57.csv")}
    assert {grupos[r] for r in extra} == {(11, 1)}
    vecinos = {r for r, par in grupos.items() if firmas[par]["ganadas"]}
    assert len(vecinos) == 5 and not vecinos.intersection(extra)

    print("trits,padre_peor,peor,denominador,resto_total,ganancia_vecinos,ganancia_palabra")
    for anterior in tabla(e, "76_total.csv"):
        a = anterior["trits"]
        q = 3**a
        restante = {}
        total_vecino = total_palabra = 0
        for r, fila in anchos.items():
            libres = q - fila[f"hasta_{a}"]
            grupo = firmas[grupos[r]]
            b = extra[r]["ganadas_binarias"] if r in extra else 0
            v = grupo["ganadas"]
            assert not b*v
            restante[r] = (grupo["con_vecino"]-b)*libres
            assert 0 <= restante[r] <= grupo["con_signo"]*libres
            total_vecino += v*libres
            total_palabra += b*libres
        suma = sum(restante.values())
        peor = max(restante.values())
        candidato = min(r for r, valor in restante.items() if valor == peor)
        assert suma+total_vecino+total_palabra == anterior["resto_total"]
        assert total_vecino == firmas[16, 2]["ganadas"] * (
            q*len(vecinos) - sum(anchos[r][f"hasta_{a}"] for r in vecinos))
        if a == 12:
            assert total_palabra == sum(f["ganadas_mixtas"] for f in extra.values())
            assert candidato == 65535 and 10**12*peor < 498372*2**373*q
        print(a, candidato, peor, q*2**373, suma, total_vecino, total_palabra, sep=",")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--evidencia", type=Path, required=True)
    verificar(parser.parse_args().evidencia)
