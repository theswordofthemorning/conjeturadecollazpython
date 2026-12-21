"""Tablas de la fase 4 regenerables desde la planilla y el índice versionados."""
from collections import Counter
import csv
import json
from pathlib import Path

from .caja import controlar

ESQUEMA = """
CREATE TABLE fase4tandas (
    codigo TEXT PRIMARY KEY,
    nivel INTEGER NOT NULL CHECK (nivel BETWEEN 0 AND 5),
    marcha INTEGER NOT NULL CHECK (marcha BETWEEN 1 AND 5),
    salida TEXT NOT NULL CHECK (salida IN ('estructural','muro','control')),
    resultado TEXT NOT NULL, pregunta TEXT NOT NULL,
    falta TEXT NOT NULL, estado TEXT NOT NULL, objeto TEXT NOT NULL,
    arriba TEXT NOT NULL, abajo TEXT NOT NULL,
    origen TEXT NOT NULL, suficiente TEXT NOT NULL, ganancia TEXT NOT NULL,
    cambio TEXT NOT NULL, especie TEXT NOT NULL,
    retirados INTEGER NOT NULL CHECK (retirados>=0),
    apoyo INTEGER REFERENCES fase4tandas(numero),
    numero INTEGER NOT NULL UNIQUE CHECK (numero>0),
    clave TEXT NOT NULL UNIQUE REFERENCES claves_actuales(clave),
    fuentes TEXT NOT NULL, detalle TEXT NOT NULL
) STRICT;
CREATE TABLE fase4metodos (
    nivel INTEGER NOT NULL, fase INTEGER NOT NULL CHECK (fase BETWEEN 1 AND 3),
    metodo TEXT PRIMARY KEY, estado TEXT NOT NULL, resultado TEXT NOT NULL,
    hipotesis TEXT NOT NULL, fuente TEXT NOT NULL
) STRICT;
CREATE TABLE fase4vinculos (
    metodo TEXT NOT NULL REFERENCES fase4metodos(metodo),
    pieza TEXT NOT NULL REFERENCES mapa_piezas(id),
    principal INTEGER NOT NULL CHECK (principal IN (0,1)),
    PRIMARY KEY(metodo,pieza)
) STRICT;
CREATE UNIQUE INDEX fase4principal ON fase4vinculos(pieza) WHERE principal=1;
CREATE TABLE fase4referencia (
    id TEXT PRIMARY KEY, metodo TEXT NOT NULL, salida TEXT NOT NULL,
    motivo TEXT NOT NULL, clave TEXT NOT NULL UNIQUE REFERENCES claves_actuales(clave)
) STRICT;
CREATE TABLE fase4coste (
    numero INTEGER PRIMARY KEY REFERENCES fase4tandas(numero),
    segundos TEXT NOT NULL, usuario TEXT NOT NULL, sistema TEXT NOT NULL,
    max_rss_kib INTEGER NOT NULL CHECK(max_rss_kib>0)
) STRICT;
CREATE VIEW fase4balance AS
SELECT muestra, salida, count(*) AS cantidad
FROM (SELECT 'A307–A326' AS muestra, salida FROM fase4referencia
      UNION ALL
      SELECT 'F4-01–F4-20', salida FROM fase4tandas WHERE numero<=20)
GROUP BY muestra, salida;
CREATE VIEW fase4consultas AS
SELECT m.nivel, m.fase, v.metodo, v.pieza, a.referencia, a.afirmacion_id
FROM fase4vinculos AS v
JOIN fase4metodos AS m ON m.metodo=v.metodo
JOIN mapa_afirmaciones AS a ON a.pieza=v.pieza
WHERE v.principal=1;
"""


def leer(archivo):
    return json.loads(archivo.read_text(encoding="utf-8"))


def preparar_fase4(archivo, raiz, mapa, altas):
    carpeta = Path(archivo).resolve().parent
    fichas = leer(carpeta/"fichas.json")
    anteriores = leer(carpeta/"referencia.json")
    tandas = controlar(leer(Path(archivo)), carpeta)
    fichas_registro = {a["clave"]: a for a in altas}
    piezas = leer(Path(mapa))["piezas"]
    visibles = {clave for pieza in piezas for clave in pieza["afirmaciones"]}
    for t in tandas:
        ficha = fichas_registro.get(t["clave"], {})
        if t["estado"] != ficha.get("estado"):
            raise ValueError(f"Estado distinto del registro en {t['codigo']}")
        if (t["codigo"] not in ficha["notas"] or
                ficha["fuente"] not in {Path(nombre).name for nombre in t["fuentes"]}):
            raise ValueError(f'La referencia de {t["codigo"]} difiere entre registro y planilla')
        if t["clave"] not in visibles:
            raise ValueError(f"Falta el enlace de {t['codigo']} con el mapa de investigación")
    if [t["id"] for t in anteriores] != [f"A{i}" for i in range(307, 327)]:
        raise ValueError("Referencia incompleta")
    with (carpeta/"evidencia"/"coste.csv").open(encoding="utf-8") as f:
        coste = [(int(t["numero"]), t["segundos"], t["usuario"], t["sistema"],
                  int(t["max_rss_kib"])) for t in csv.DictReader(f)]
    vinculadas = []
    for f in fichas:
        if not (Path(raiz)/f["fuente"].split("#")[0]).is_file():
            raise ValueError(f"Falta la fuente de {f['metodo']}")
        for clave in f["piezas"] or [f["dentro_de"]]:
            vinculadas.append((f["metodo"], clave, int(bool(f["piezas"]))))
    asignadas = Counter(p for _, p, principal in vinculadas if principal)
    previas = {p["id"] for p in piezas if not p["id"].startswith("fase4")}
    if asignadas != Counter(previas):
        raise ValueError("La tabla de métodos debe asignar cada pieza previa una vez")

    campos = ("codigo", "nivel", "marcha", "salida", "resultado", "pregunta", "falta",
              "estado", "objeto", "arriba", "abajo", "origen", "suficiente", "ganancia",
              "cambio", "especie")
    adicionales = ("retirados", "apoyo", "numero", "clave", "fuentes", "detalle")
    filas = []
    for t in tandas:
        extras = {c: v for c, v in t.items() if c not in campos+adicionales}
        extras["restos_retirados"] = t["retirados"]
        filas.append(tuple(t[c] for c in campos)+(len(t["retirados"]), t.get("apoyo"),
                    t["numero"], t["clave"], json.dumps(t["fuentes"], ensure_ascii=False),
                    json.dumps(extras, ensure_ascii=False)))
    metodos = ("nivel", "fase", "metodo", "estado", "resultado", "hipotesis", "fuente")
    referencia = ("id", "metodo", "salida", "motivo", "clave")
    return ESQUEMA, {
        "fase4tandas": (campos+adicionales, filas),
        "fase4metodos": (metodos, [tuple(f[c] for c in metodos) for f in fichas]),
        "fase4vinculos": (("metodo", "pieza", "principal"), vinculadas),
        "fase4referencia": (referencia, [tuple(t[c] for c in referencia) for t in anteriores]),
        "fase4coste": (("numero", "segundos", "usuario", "sistema", "max_rss_kib"), coste),
    }
