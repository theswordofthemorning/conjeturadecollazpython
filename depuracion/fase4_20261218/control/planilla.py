"""Pruebas de decisión, trazabilidad de las tandas y controles numéricos cortos."""
from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from csv import DictReader
from decimal import Decimal
from fractions import Fraction
import json
from pathlib import Path
import sys

AQUI = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(AQUI))
from caja import controlar, CajaDeCambiosAutomatica as Caja, informe


def pruebas_reglas(tandas):
    assert Caja.decidir([], "padre", 1).marcha == 4
    assert Caja.decidir(tandas[:1], "padre", 1).marcha == 3
    assert Caja.decidir(tandas[:7], "mapas", 1, 7, tandas[6]["via"]).marcha == 1
    assert Caja.decidir(tandas[:7], "mapas", 1, 7, "otra").marcha == 4
    assert Caja.decidir(tandas[:8], "mapas", 1, 7, tandas[6]["via"]).marcha == 2
    assert Caja.decidir(tandas[:12], "pareja", 5).nivel == 1
    assert Caja.decidir(tandas[:13], "pareja", 5).nivel == 2
    pista = dict(tandas[3], sin_identificar=True)
    assert Caja.decidir([pista], "mapas", 5).nivel == 2
    assert Caja.decidir([dict(pista, nivel=0)], "mapas", 5).nivel == 0
    limite = dict(tandas[6], salida="muro")
    assert Caja.decidir([limite]*3, "padre", 5).nivel == 5
    for numero, campo, valor in [(3, "contrastes", ["a", "a"]), (8, "apoyo", 6),
                                 (14, "arriba", ""), (16, "retirados", [212383]),
                                 (20, "estado", "medido")]:
        copia = deepcopy(tandas)
        copia[numero-1][campo] = valor
        try:
            controlar(copia)
        except ValueError:
            continue
        raise AssertionError(f"Se aceptó una tanda inválida {numero}, {campo}")


def tabla(nombre):
    with (AQUI/"evidencia"/nombre).open(encoding="utf-8") as f:
        return list(DictReader(f))


def verificar(anteriores):
    tandas = controlar(json.loads((AQUI/"tandas.json").read_text(encoding="utf-8")))
    assert len(tandas) >= 20
    informe(tandas)
    grupo = tandas[:20]
    pruebas_reglas(grupo)
    assert {t["nivel"] for t in grupo} == set(range(6))
    assert Counter(t["salida"] for t in grupo) == dict(estructural=4, muro=4, control=12)
    base = json.loads((AQUI/"referencia.json").read_text(encoding="utf-8"))
    assert [t["id"] for t in base] == [f"A{j}" for j in range(307, 327)]
    assert Counter(t["salida"] for t in base) == dict(estructural=9, muro=7, control=4)
    archivo = {t["id"]: t for t in json.loads(anteriores.read_text(encoding="utf-8"))}
    for t in base:
        previo = archivo[t["id"]]
        assert t["metodo"] == previo["metodo"] and t["clave"] == previo["casos"][0]["clave"]
    coste = tabla("coste.csv")
    assert [int(d["numero"]) for d in coste] == list(range(1, 21))
    assert all(int(f["max_rss_kib"]) > 0 for f in coste)
    assert sum(Decimal(f["segundos"]) for f in coste) == Decimal("107.58")
    assert sum(Decimal(f["segundos"]) for f, t in zip(coste, grupo)
               if t["marcha"] == 1) == Decimal("23.84")
    palabras = tabla("07.csv")
    assert sum(int(f[c]) for c in ("expansivas", "intermedias", "lentas")
               for f in palabras) == 8388584
    datos = tabla("16.csv")
    assert len(datos) == 45 and all(int(f["libres"]) == 0 for f in datos if int(f["k"]) < 3)
    assert sum(int(d["signo0"]) for d in datos if int(d["k"]) == 3)*2801 == 59101046781
    assert tabla("17.csv")[0]["nuevas"] == "59101046781"
    assert Fraction(1, 2)+Fraction(1, 8)+Fraction(1, 16) == Fraction(11, 16)
    print("Referencia y controles válidos. Los datos simulados de prueba se descartaron.")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--referencia", type=Path, default=AQUI.parent/"zorro20261213"/"tandas.json")
    verificar(p.parse_args().referencia)
