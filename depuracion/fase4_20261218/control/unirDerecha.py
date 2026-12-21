"""Cruce de F4-114 con la segunda salida, por clases y por totales."""
from argparse import ArgumentParser
from csv import DictReader
from pathlib import Path


def leer(ruta):
    with ruta.open(encoding="utf-8") as f:
        for fila in DictReader(f):
            yield {k: int(v) for k, v in fila.items()}


def origen(r):
    w = 0
    for _ in range(16):
        w += r % 2
        r = (3*r+1)//2 if r % 2 else r//2
    return w, r % 3


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--evidencia", type=Path, required=True)
    parser.add_argument("--union", type=Path, required=True)
    parser.add_argument("--cifras", type=int, required=True)
    parser.add_argument("--binario", type=Path, required=True)
    op = parser.parse_args()
    e = op.evidencia
    bases = {u["padre"]: u for u in leer(e/"76.csv")}
    flags = {(u["peso16"], u["resto3"]): u["con_vecino"] for u in leer(e/"112.csv")}
    descuento = {u["padre"]: u["ganadas_binarias"] for u in leer(e/"111.csv")}
    anterior = {u["trits"]: u for u in leer(e/"114.csv")}
    tabla = {(u["padre"], u["b"]): u for u in leer(op.union)}
    pesos = {r: origen(r) for r in bases}
    padres = sorted(r for r, (w, _) in pesos.items() if w == 16)
    assert len(bases) == 6800 and len(padres) == 5 and len(descuento) == 5
    assert len(tabla) == (op.cifras+1)*5 and op.cifras >= 12
    with op.binario.open("rb") as f:
        for r in padres:
            marcas = f.read(3**op.cifras)
            assert len(marcas) == 3**op.cifras and max(marcas) <= 3
            q = tabla[r, op.cifras]
            assert marcas.count(3) == q["ambas"]
            assert len(marcas)-marcas.count(0) == q["union"]
            assert marcas.count(2) == q["derechas"]-q["ambas"]
            assert marcas.count(1) == q["directas"]-q["ambas"]
        assert not f.read()
    print("cifras,peor,abiertas,denominador,suma,ganadas,peor_x10a12,media_x10a12")
    for b in range(op.cifras+1):
        a = min(b, 12)
        nuevo = {}
        ganadas = 0
        D = 2**373*3**b
        for r in bases:
            nro = flags[pesos[r]]-descuento.get(r, 0)
            libres = (3**a-bases[r][f"hasta_{a}"])*3**(b-a)
            antes = libres*nro
            if r in padres:
                g = tabla[r, b]
                assert g["union"] == g["directas"]+g["derechas"]-g["ambas"]
                if b <= 12:
                    assert g["directas"] == bases[r][f"hasta_{b}"]
                assert g["directas"] >= 3**b-libres
                libres = 3**b-g["union"]
            nuevo[r] = libres*nro
            assert 0 <= nuevo[r] <= antes
            ganadas += antes-nuevo[r]
        suma = sum(nuevo.values())
        peor = max(nuevo.values())
        padre = min(r for r in bases if nuevo[r] == peor)
        assert suma+ganadas == anterior[a]["resto_total"]*3**(b-a)
        if b == 12:
            assert 10**12*peor < 471175*D
        if b == 14:
            assert 10**12*peor < 470187*D and padre == 327679
        print(b, padre, peor, D, suma, ganadas, -(-10**12*peor//D),
              -(-10**12*suma//(D*6800)), sep=",")


if __name__ == "__main__":
    main()
