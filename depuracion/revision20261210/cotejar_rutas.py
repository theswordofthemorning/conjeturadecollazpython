"""Reproduce los controles acotados del acta del 10 de diciembre."""
from fractions import Fraction
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "revision20261209"))
from cotejar_radio_descenso import carrera, ejemplo
from cotejar_tres_familias import etiqueta, pasa
from criba_predecesoras import construir


def cruce_ocho():
    for t in (8, 12):
        modulo = 2**(t+11)
        traslado = modulo * (6*3**(t+11)+1)
        for sector in (3, 7):
            ambos = solo_tres = 0
            solo_cuarto = []
            for u in range(1, 2048, 2):
                if 3**(t-2)*u % 8 != sector:
                    continue
                m = 2**t*u-1
                tres, cuarto, _ = carrera(m, t, 8)[0]
                assert (tres, cuarto) == carrera(m+traslado, t, 8)[0][:2]
                ambos += tres and cuarto
                solo_tres += tres and not cuarto
                if cuarto and not tres:
                    solo_cuarto.append(m)
            print(t, sector, "sólo tres / ambos / sólo cuarto:", solo_tres, ambos, solo_cuarto)
            assert ambos == 0
            assert solo_tres == {(8, 3): 3, (8, 7): 3, (12, 3): 19, (12, 7): 9}[t, sector]
            assert solo_cuarto == ([3387391, 7581695] if (t, sector) == (12, 3) else [])
    for m in (3387391, 7581695):
        y, peso = etiqueta(m, 22)
        a = (2*y-1)//3
        assert (y, peso) == etiqueta(m-4, 22) and peso == 14
        assert etiqueta(a, 1) == (y, 1) and a < m and 2*3**13 < 2**22


def menores_equilibrados(m, k):
    destino, peso = etiqueta(m, k)
    capa = {(destino, peso)}
    for faltan in range(k, 0, -1):
        anterior = set()
        for y, impares in capa:
            if impares < faltan:
                anterior.add((2*y, impares))
            if impares and y % 3 == 2:
                anterior.add(((2*y-1)//3, impares-1))
        capa = anterior
    return sorted(a for a, _ in capa if a < m)


def cruce_treinta():
    m = 534556671
    encuentro = (30, 30, 5207631365)
    assert ejemplo(m) == (42, [None, None, None, encuentro])
    assert etiqueta(m, 30) == etiqueta(m-4, 30) == (encuentro[2], 21)
    assert menores_equilibrados(m, 29) == []
    assert menores_equilibrados(m, 30) == [m-6, m-4]
    assert m % 3 == 0 and pasa(m, 0, 32)

    modulo, _, tachados = construir(9)
    inverso = pow(2**30, -1, modulo)
    prefijos = 0
    for resto in range(modulo):
        if resto not in tachados:
            candidato = m + 2**30 * (((resto-m)*inverso) % modulo)
            prefijos += pasa(candidato, 0, 6)
    colas = sum(pasa(m + (k << 30), 7, 32) for k in range(4))
    assert (prefijos, colas) == (10484, 4)
    print("Paso 30, destino y peso:", etiqueta(m, 30))
    print("Restos ternarios, extensiones binarias, clases:", prefijos, colas, prefijos*colas)


def par_del_cuarto():
    for b in range(1, 17):
        t = 3*b
        for u in range(1, 32, 2):
            m = 2**t*u-1
            x = 9**b*u-5
            assert etiqueta(m-4, t) == (x, 2*b)
            assert etiqueta(m, t) == (3**b*(x+5)-1, t)


def radio_512():
    assert (3**512).bit_length()-1-512-3 == 296
    cola = 3*Fraction(sum(comb(2048, j) for j in range(1101, 2049)), 2**2048)
    for h, esperados in [(8, (19, 9)), (15, (3829, 3053))]:
        for signo, esperado in zip((1, -1), esperados):
            cuenta = 0
            for x in range(1, 2**h+1):
                y, s = etiqueta(x, h)
                z, q = etiqueta(9*x+signo, h)
                cuenta += y == z and s == q+2
            assert cuenta == esperado
            milesimas_por_ciento = (Fraction(cuenta, 2**h)-cola)*100000
            print(h, signo, cuenta, 2**h, "milésimas de % garantizadas:", int(milesimas_por_ciento))


if __name__ == "__main__":
    cruce_ocho()
    cruce_treinta()
    par_del_cuarto()
    radio_512()
