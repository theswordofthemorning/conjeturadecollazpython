"""Integrar la cuenta binaria de peso 16 en los cruces ya comprobados."""
from argparse import ArgumentParser
from csv import DictReader
from pathlib import Path


def leer(fichero):
    with fichero.open(encoding="utf-8") as f:
        return [{k: int(n) for k, n in d.items()} for d in DictReader(f)]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--evidencia", type=Path, required=True)
    parser.add_argument("--alturas", type=Path, required=True)
    parser.add_argument("--cifras", type=int, required=True)
    op = parser.parse_args()
    e = op.evidencia
    assert op.cifras >= 12
    D = 2**373
    anteriores = leer(e/"112.csv")
    original = next(f["con_vecino"] for f in anteriores if (f["peso16"], f["resto3"]) == (16, 2))
    altas = {(u["padre"], u["b"]): u["union"] for u in leer(e/"derecha.csv")}
    cruces = {f["cifras"]: f for f in leer(e/"unionDerecha.csv")}
    otra = max(f["con_vecino"] for f in anteriores if f["peso16"] < 16)
    assert otra*10**12 < 404138*D
    print("K,cifras,peor,abiertas,denominador,suma,binario_x10a12,peor_x10a12,media_x10a12")
    anterior = original
    for fila in leer(op.alturas):
        k, junta, final, n, prefijos, carga = fila.values()
        assert (junta, final) == (68, 389) and 0 < n <= prefijos <= 2**52
        assert otra < carga <= anterior and (k > 1 or carga == original)
        anterior = carga
        for a in range(op.cifras+1):
            Q = 3**a
            mixtas = {r: Q-u for (r, b), u in altas.items() if b == a}
            assert len(mixtas) == 5
            factor = max(mixtas.values())
            peor = min(r for r in mixtas if mixtas[r] == factor)
            u = carga*factor
            total = cruces[a]["suma"]-(original-carga)*sum(mixtas.values())
            assert u >= otra*Q and 0 < u <= cruces[a]["abiertas"] and total >= u
            if k == 10:
                assert 10**12*carga < 476656*D
                if a == 14:
                    assert 10**12*u < 448568*D*Q and peor == 327679
            print(k, a, peor, u, D*Q, total, -(-10**12*carga//D),
                  -(-10**12*u//(D*Q)), -(-10**12*total//(D*Q*6800)), sep=",")


if __name__ == "__main__":
    main()
