"""Reglas de Omar para una tanda. Sólo lee la planilla de esta fase."""
from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
import json

AQUI = Path(__file__).resolve().parent


class NivelesDeAbstraccion:
    nombres = ("cajón", "casa", "barrio", "ciudad", "planeta", "especie")
    objetos = ("pareja", "padre", "grupo", "población", "signos", "mapas")

    @classmethod
    def decidir(cls, historia, objeto):
        elegido = cls.objetos.index(objeto)
        if not historia:
            return elegido, "objeto de la primera pregunta"
        anterior = historia[-1]
        nivel = anterior["nivel"]
        if anterior.get("sin_identificar"):
            return max(0, nivel-1), "localizar un testigo"
        muro = anterior.get("obstaculo")
        if muro and any(t.get("obstaculo") == muro and t["pregunta"] != anterior["pregunta"]
                        for t in historia[:-1]):
            return min(5, nivel+1), "reaparece el obstáculo"
        if len(historia) >= 3 and all(t["salida"] == "muro" for t in historia[-3:]):
            return min(5, nivel+1), "tres límites consecutivos"
        return elegido, "objeto de la pregunta"


@dataclass(frozen=True)
class Eleccion:
    nivel: int
    marcha: int
    motivo: str
    esfuerzo: str


class CajaDeCambiosAutomatica:
    marchas = ("", "Lean", "doble cuenta exacta", "ensayo amplio",
               "exploración breve", "lectura y analogía")

    @classmethod
    def decidir(cls, historia, objeto, marcha, apoyo=None, via=None):
        if not 1 <= marcha <= 5:
            raise ValueError("Se requieren marchas de 1 a 5")
        nivel, motivo = NivelesDeAbstraccion.decidir(historia, objeto)
        esfuerzo = "coste de la prueba elegida"
        if historia and historia[-1].get("sorpresa"):
            marcha, esfuerzo = 3, "contrastar la sorpresa"
        elif historia and historia[-1]["marcha"] == 1 and marcha == 1:
            marcha, esfuerzo = 2, "salir de primera tras certificar"
        elif marcha == 1:
            if not any(t["numero"] == apoyo and t["marcha"] in (3, 4)
                       and t.get("prometedora") and via and t.get("via") == via
                       for t in historia):
                marcha, esfuerzo = 4, "falta un ensayo favorable de esta vía"
            else:
                esfuerzo = f"ensayo favorable {apoyo:02d}"
        return Eleccion(nivel, marcha, motivo, esfuerzo)


def controlar(filas, directorio=AQUI):
    historial = []
    campos = ("pregunta", "objeto", "resultado", "arriba", "abajo", "falta",
              "origen", "suficiente", "ganancia", "fuentes", "cambio")
    for i, t in enumerate(filas, 1):
        if (t.get("numero") != i or t.get("codigo") != f"F4-{i:02d}"
                or any(not t.get(c) for c in campos)):
            raise ValueError(f"Tanda {i} incompleta o fuera de orden")
        if t["salida"] not in ("estructural", "muro", "control"):
            raise ValueError(f"Revisar clasificación de {i}")
        if t["estado"] not in ("demostrado", "medido", "conjeturado", "refutado"):
            raise ValueError(f"Revisar evidencia de {i}")
        if t["salida"] == "estructural" and t["estado"] != "demostrado":
            raise ValueError(f"Falta la prueba de {i}")
        eleccion = CajaDeCambiosAutomatica.decidir(
            historial, t["objeto"], t["solicitud"], t.get("apoyo"), t.get("via"))
        if (t["nivel"], t["marcha"]) != (eleccion.nivel, eleccion.marcha):
            raise ValueError(f"Revisar cambio de {i}. Corresponde {eleccion}")
        if t["marcha"] == 1 and not any(f.endswith(".lean") for f in t["fuentes"]):
            raise ValueError(f"Falta fuente Lean en {i}")
        if t["marcha"] == 2 and len(set(t.get("contrastes", []))) < 2:
            raise ValueError(f"Faltan los dos recuentos de {i}")
        if not isinstance(t["retirados"], list) or not isinstance(t["especie"], str):
            raise ValueError(f"Revisar retiros y contraste de especie en {i}")
        if t["retirados"] and (t["estado"] != "demostrado" or not t.get("prueba_retiro")):
            raise ValueError(f"Retiro sin prueba declarada en {i}")
        for archivo in t["fuentes"]:
            if not (directorio/archivo).is_file():
                raise ValueError(f"Tanda {i}, falta {archivo}")
        historial.append(t)
    return historial


def informe(filas):
    grupo = filas[:20]
    print("Tandas", len(filas), "En la primera prueba", len(grupo))
    print("Salidas", dict(Counter(t["salida"] for t in grupo)))
    print("Niveles", dict(Counter(t["nivel"] for t in grupo)))
    print("Marchas", dict(Counter(t["marcha"] for t in grupo)))
    print("Padres retirados", len({r for t in grupo for r in t["retirados"]}))
    print("En primera", [t["numero"] for t in grupo if t["marcha"] == 1])
    print("Aportes de especie", [t["numero"] for t in grupo if t["especie"]])
    if filas:
        print("Última", filas[-1]["numero"], filas[-1]["resultado"])


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--planilla", type=Path, default=AQUI/"tandas.json")
    p.add_argument("--objeto", choices=NivelesDeAbstraccion.objetos)
    p.add_argument("--marcha", type=int, choices=range(1, 6), default=5)
    p.add_argument("--apoyo", type=int)
    p.add_argument("--via", help="Misma vía declarada en el ensayo de apoyo")
    op = p.parse_args()
    anteriores = controlar(json.loads(op.planilla.read_text(encoding="utf-8")), op.planilla.parent)
    informe(anteriores)
    if op.objeto:
        e = CajaDeCambiosAutomatica.decidir(anteriores, op.objeto, op.marcha, op.apoyo, op.via)
        print("Siguiente", len(anteriores)+1, NivelesDeAbstraccion.nombres[e.nivel],
              e.marcha, CajaDeCambiosAutomatica.marchas[e.marcha])
        print(e.motivo, e.esfuerzo, sep=" · ")
