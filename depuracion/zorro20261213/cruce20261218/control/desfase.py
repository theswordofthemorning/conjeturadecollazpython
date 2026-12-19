"""Contraste de las dos clasificaciones dentro del intervalo128 de Lean."""
from argparse import ArgumentParser
from csv import DictReader
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from futuros import clasica, techos
from lectura import MODULO, precalcular


def fechas(y):
    bits = max(y.bit_length()-1, 0)
    largo, doble = techos(y)
    breve = 72282*bits//10000
    salida = largo-breve+2*doble
    return breve, largo, doble, salida, largo+doble+1


def ejecutar_lean(lean):
    filas = 0
    with lean.open(encoding="utf-8") as f:
        for fila in DictReader(f):
            x = int(fila["x"])
            a, b, _, k, c = fechas(x)
            assert [a, b, k, c] == [int(fila[h]) for h in
                                    ("fin_temprano", "fin_tardio", "desfase", "ultima")]
            prefijo = clasica(x, c)
            uno = 1 in prefijo
            repite = len(set(prefijo)) < len(prefijo)
            estados = uno, repite, repite and not uno, not repite and not uno
            assert [str(v).lower() for v in estados] == [
                fila[h] for h in ("uno", "repite", "otro", "sigue")]
            ruta = clasica(x, 12)
            assert len(set(ruta[1:])) == int(fila["marcas"])
            assert max(ruta[1:]) == int(fila["altura"])
            total = sum(sum(set(ruta).intersection(clasica(y, techos(y)[0])))
                        for y in range(19, 19+24*16, 24))
            assert total == int(fila["pago"])
            for i, valor in enumerate(ruta):
                assert valor <= 2**((i+1)//2+1)*x
            filas += 1
    assert filas == 25


def muestra(tipo, t, origenes, tablas):
    uno = repetida = abierta = otras = ciclo = ambas = buenas = vacias = 0
    cantidad = len(origenes)
    for y in origenes:
        assert 0 < y < 75497472
        a, b, d, k, c = fechas(y)
        ruta = clasica(y, c)
        llega = 1 in ruta
        repite = len(set(ruta)) < len(ruta)
        uno += llega
        repetida += repite
        abierta += not (repite or llega)
        otras += repite and not llega
        tabla = tablas[d]
        m = min((tabla[z] for z in ruta[:b+1] if z in tabla), default=0)
        vacias += m == 0
        objetivo = clasica(m, k)[-1]
        visto = objetivo in ruta[:c]
        ciclo += visto
        ambas += visto == repite
        # En esta muestra, gracias a intervalo128, m es correcto sólo si vale 1.
        if m == 1 and d >= 3 and not any(z in tabla for z in ruta[:a+1]):
            buenas += 1
            assert llega and visto and repite
            assert ruta.index(objetivo) > a
    assert otras == 0 and uno + abierta == cantidad and repetida <= uno
    print(tipo, t, cantidad, uno, repetida, otras, abierta, vacias, ciclo, ambas, buenas, sep=",")


def ejecutar(lean, padres, uniformes, naturales, periodos):
    ejecutar_lean(lean)
    assert 1 <= periodos <= 128 and 1 <= naturales < 75497472
    lista = [int(s.split()[0]) for s in padres.read_text().splitlines()]
    assert len(lista) == len(set(lista)) == 6800
    with uniformes.open(encoding="utf-8") as f:
        cantidades = {int(a["bits"]): int(a["con_signo"]) for a in DictReader(f)}
    tablas = [precalcular(lista, i, cantidades[i]) for i in range(5)]
    print("serie,t,tamano,uno,repitio,otro,abierto,sin_etiqueta,ciclo_diana,acuerdo,buenas")
    muestra("natural", 0, range(1, naturales+1), tablas)
    for t in range(periodos):
        muestra("padres", t, [r+MODULO*t for r in lista], tablas)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--lean", type=Path, required=True)
    p.add_argument("--padres", type=Path, required=True)
    p.add_argument("--uniformes", type=Path, required=True)
    p.add_argument("--naturales", type=int, required=True)
    p.add_argument("--periodos", type=int, required=True)
    ejecutar(**vars(p.parse_args()))
