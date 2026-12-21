"""Dos relojes sobre las casillas supervivientes del piloto."""
from argparse import ArgumentParser
from csv import DictReader
from pathlib import Path


def directo(n, fin):
    marcas = []
    for j in range(fin+1):
        if n == 1:
            return j, marcas
        if n % 4 == 3:
            marcas.append(j)
        n = (3*n+1)//2 if n%2 else n//2
    raise ValueError(n)


def clasico(n, fin):
    impares = []
    i = 0
    while n != 1 and i <= fin:
        if n%2:
            impares.append(i)
            n = 3*n+1
        else:
            n //= 2
            i += 1
    if n != 1:
        raise ValueError(n)
    return i, [a for a, b in zip(impares, impares[1:]) if b == a+1]


def analizar(datos, bits, fecha, fin):
    factor = 589824*2**(fecha-16)
    print("t,muestra,ultima_llegada,marcas_corte,primer_cero,proxima_positiva,ultima_positiva")
    for fila in datos:
        t, x, y, w = (int(fila[k]) for k in ("t","origen","sitio_corte","peso_corte"))
        assert x == 212383+589824*t
        total = [0]*(fin-fecha+1)
        ultima = 0
        for q in range(2**bits):
            n = x+factor*q
            j, fechas = clasico(n, fin)
            a, marcas = directo(y+3**(w+2)*q, fin-fecha)
            assert j == a+fecha
            assert [i-fecha for i in fechas if i>=fecha] == marcas
            ultima = max(ultima, j)
            for k in marcas:
                total[k] += 1
        cero = total.index(0)
        positiva = next((k+fecha for k in range(cero+1,len(total)) if total[k]), "")
        final = max((k+fecha for k,s in enumerate(total) if s), default="")
        print(t,2**bits,ultima,total[0],cero+fecha,positiva,final,sep=",")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--datos", type=Path, required=True)
    p.add_argument("--bits", type=int, required=True)
    p.add_argument("--corte", type=int, required=True)
    p.add_argument("--fin", type=int, required=True)
    op = p.parse_args()
    assert 2 <= op.bits <= 16 and 16 <= op.corte < op.fin
    with op.datos.open(encoding="utf-8") as f:
        analizar(DictReader(f),op.bits,op.corte,op.fin)
