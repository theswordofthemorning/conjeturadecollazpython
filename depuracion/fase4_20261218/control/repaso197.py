"""Control con binomiales, productos racionales y reconstrucción de las filas."""
from argparse import ArgumentParser
from collections import Counter
from csv import DictReader
from fractions import Fraction
from math import ceil, comb, prod
from pathlib import Path


def comprobar_marcas(tabla):
    producto = prod(Fraction(6*j+2, 6*j+3) for j in range(1, 198))
    assert producto > Fraction(2, 5)
    assert 2*2**339//(3**197*producto) == 553802658
    lista = [(int(r["pares"]), int(r["m"])) for r in tabla]
    assert lista == sorted(set(lista))
    assert all(137 <= e <= 142 for e, _ in lista)
    assert [n for e, n in lista if e == 137] == [7296799, 7546631]
    for e, m in lista:
        assert m % 2 == 1 and 3**197*m <= 5*2**(197+e)
        y, p = m, 0
        for i in range(197+e):
            assert y > 2
            p += y % 2
            y = y//2 if y % 2 == 0 else (3*y-1)//2
        assert y == 2 and p == 197
    casos = Counter(e-137 for e, _ in lista)
    assert [casos[i] for i in range(6)] == [2, 3, 5, 20, 52, 161]
    assert sum(casos[i]*comb(54-i, 5-i) for i in range(6)) == 7342256
    return casos


def peso_padre(r):
    w = 0
    for i in range(1, 17):
        w += r % 2
        r = r//2 if r % 2 == 0 else (3*r+1)//2
        assert 3**w > 2**i
    return w


def cotas():
    g = Fraction(3**246, 2**388)
    assert Fraction(37, 10) < g < Fraction(15, 4)
    assert 3**197 > g*(10**90+32)+5
    assert g*32+5 < (Fraction(15, 4)-g)*10**90
    assert 10000*15*8**99 < 4*3**197
    assert 15*8**21 < 4*3**41
    assert Fraction(9, 8)**20 < Fraction(111, 10)
    for m in range(1, 13):
        v, k = m, 0
        for d in range(63):
            if v == 5:
                assert 3**k <= 2**d
                break
            k += v % 2
            v = v//2 if v % 2 == 0 else (3*v-1)//2
    for d in range(389):
        for p in range(d+1):
            a, b = 3**p*2**388, 3**246*2**d
            assert a >= b or 1000*a <= 999*b
            assert a <= b or 1000*a >= 1001*b
    instantes = []
    for t in range(6):
        i = next(u for u in range(50)
                 if 3**(197+u)*2**388 >= 3**246*2**(334+t+u))
        instantes.append(334+t+i)
    assert instantes == [375, 378, 380, 383, 386, 388]
    return instantes


def comparar_relojes(filas, casos, instantes, padres):
    total = Counter()
    assert len(filas) == len(padres) == 6800
    assert {int(f["r"]) for f in filas} == padres
    for fila in filas:
        k = peso_padre(int(fila["r"]))-11
        assert 0 <= k <= 5
        suma = sum(casos[i]*comb(38-i, k-i) for i in range(k+1))
        cuentas = {str(v): int(fila[str(v)]) for v in instantes+["lento"]}
        assert suma == sum(cuentas.values()) and cuentas["lento"] > 0
        total.update(cuentas)
    assert [total[str(v)] for v in instantes] == [530, 3230, 38105, 191520, 874200, 0]
    assert total["lento"] == 26833530 and sum(total.values()) == 27941115
    print("Padres por peso", sorted(Counter(map(peso_padre, padres)).items()))
    print("Mínimos en 388", dict(total))


def cobro(q, plazo, altura):
    # Número de palabras que cruzan justo al final, por sustracción
    # de las que tienen un primer cruce en un instante anterior.
    pasos = []
    gasto = Fraction()
    disponibles = Fraction(1)
    for i in range(1, plazo+1):
        for p in range(1, i+1):
            if 3**(p+2) <= 2**(i+q) or 3**(p+1) > 2**(i+q-1):
                continue
            n = comb(i, p)
            for j, k, c in pasos:
                if p >= k:
                    n -= c*comb(i-j, p-k)
            assert n >= 0
            pasos.append((i, p, n))
            disponibles -= Fraction(n*3**p, 4**i)
            if p > altura:
                gasto += Fraction(n, 3**p)
    assert disponibles > 0 and 3**(altura+2) < 2**(plazo+q)
    return gasto+disponibles*Fraction(81, 4**q)


def densidades(cortes, union, limites, padres):
    escala = 10**6
    pagos = {f"q{q}": cobro(q, 180, 17) for q in range(4, 15)}
    g = Fraction(3**246, 2**388)
    ancho = sum(comb(12, w-1)*(8*Fraction(2, 3)**w+3/(9*g))
                for w in range(1, 14))/2**13
    resto = 81*(2**12*Fraction(4, 3)*Fraction(1, 4)**15+2*ancho/2**15)
    assert resto < Fraction(23, 10000)
    assert len(cortes) == len(union) == len(limites) == len(padres)
    assert {int(x["r"]) for x in cortes} == padres
    nf = 0
    bajo, alto = {}, {}
    for datos, u, l in zip(cortes, union, limites, strict=True):
        r = datos["r"]
        assert u["r"] == l["r"] == r and int(datos["antes"]) == 0
        nf += sum(int(datos[k]) for k in pagos)
        libre = 1-Fraction(int(u["union17"]), 3**17)
        carga = sum(p*int(datos[k]) for k, p in pagos.items())
        bajo[r] = (libre-resto-carga)*escala//1
        alto[r] = ceil(libre*escala)
        assert bajo[r] == int(l["primera_minima_ppm"])
        assert alto[r] == int(l["primera_maxima_ppm"])
    assert min(bajo.values()) == 704308 and alto["230491"] == 739948
    assert nf == 1708192
    print("Cortes cortos", nf)
    print("Peor fila", min(bajo, key=bajo.get), min(bajo.values()), alto["230491"])
    print("Cola por millón por exceso", ceil(escala*resto))
    print("Medias en ppm", sum(bajo.values())//6800, -(-sum(alto.values())//6800))


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--padres", type=Path, required=True)
    p.add_argument("--carpeta", type=Path, required=True)
    op = p.parse_args()

    def cargar(nombre):
        with (op.carpeta / (nombre+"197.csv")).open() as entrada:
            return list(DictReader(entrada))

    with op.padres.open() as f:
        padres = {int(l.split()[0]) for l in f}
    casos = comprobar_marcas(cargar("marcas"))
    fechas = cotas()
    comparar_relojes(cargar("relojes"), casos, fechas, padres)
    densidades(cargar("cortes"), cargar("union"), cargar("cotas"), padres)


if __name__ == "__main__":
    main()
