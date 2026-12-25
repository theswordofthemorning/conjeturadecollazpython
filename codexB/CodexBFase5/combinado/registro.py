"""Registro reproducible de observaciones, separado de la captura de conversaciones.

La carga incremental sólo crea objetos ataque_* y comprueba en una
transacción el catálogo enlazado. El generador general emplea la misma
función preparar_ataque. Las observaciones se leen línea por línea.
"""

import argparse
import gzip
import hashlib
from itertools import zip_longest
import json
from pathlib import Path
import sqlite3


CARPETA = Path(__file__).resolve().parent
COLUMNAS = {
    "ataque_versiones": "version registro sha256 descripcion",
    "ataque_suplemento": "version id clave enunciado cuantificador estado fichero fuente notas",
    "ataque_referencias": "version clave huella",
    "ataque_metodos": "version metodo nombre",
    "ataque_lotes": "version lote poblacion archivo sha256 casos pruebas",
    "ataque_pruebas": "version lote metodo prueba mapa dominio parametros ley evidencia ruta",
    "ataque_enlaces": "version lote metodo prueba clave uso",
    "ataque_casos": "version lote caso padre tipo indice origen",
    "ataque_combinado": "version lote caso metodo prueba veredicto resultado",
    "ataque_resultados": "version resultado enunciado alcance evidencia ruta",
}
CAMPOS = COLUMNAS["ataque_suplemento"].split()[2:]
TIPOS = {"P": "padre", "N": "representante", "S": "superviviente"}


def exigir(condicion, nota):
    if not condicion:
        raise ValueError(nota)


def huella(archivo):
    h = hashlib.sha256()
    with archivo.open("rb") as f:
        for bloque in iter(lambda: f.read(1024*1024), b""):
            h.update(bloque)
    return h.hexdigest()


def texto(obj):
    return json.dumps(obj, ensure_ascii=False, separators=(",", ":"), allow_nan=False)


def fuente(raiz, ruta):
    archivo = (raiz/ruta).resolve()
    exigir(archivo.is_relative_to(raiz) and archivo.is_file(), ("ruta", ruta))
    return archivo


def filas_catalogo(catalogo):
    for i, alta in enumerate(catalogo["altas"], 1+catalogo["base_filas"]):
        yield (i,)+tuple(alta[k] for k in CAMPOS)


def entero(s):
    n = int(s)
    exigir(-(1 << 63) <= n < (1 << 63), "Entero grande sin codificar en decimal")
    return n


def sin_reales(s):
    raise ValueError("Número sin representación exacta en el registro " + s)


class Lectura:
    """Iterable repetible para la carga y su cotejo, sin almacenar el censo en RAM."""

    def __init__(self, lotes, pruebas, casos):
        self.lotes = lotes
        self.pruebas = pruebas
        self.casos = casos

    def __iter__(self):
        vistas = set()
        for version, lote, ruta, ficha in self.lotes:
            n, p = 0, 0
            with gzip.open(ruta, "rt", encoding="utf-8") as f:
                for linea in f:
                    caso, r, tipo, observaciones = json.loads(
                        linea, parse_int=entero, parse_float=sin_reales, parse_constant=sin_reales)
                    exigir(caso[1:] == str(r) and TIPOS.get(caso[0]) == tipo, ("caso", caso))
                    n += 1
                    indice, origen = None, None
                    if tipo == "representante":
                        indice, origen = 0, r
                    if tipo == "superviviente":
                        inicial = next(d for m, k, v, d in observaciones if k == "minimo373")
                        indice, origen = inicial["t"], inicial["x"]
                    if self.casos:
                        yield version, lote, caso, r, tipo, indice, origen
                    for m, k, v, d in observaciones:
                        prueba = lote, m, k
                        dominio, permitidos = self.pruebas[prueba]
                        exigir(dominio == tipo and v in permitidos and isinstance(d, dict),
                               ("método o dominio", caso, prueba, v))
                        vistas.add(prueba)
                        p += 1
                        if not self.casos:
                            yield version, lote, caso, m, k, v, texto(d)
            exigir((n, p) == (ficha["casos"], ficha["pruebas"]), (lote, n, p))
        exigir(vistas == set(self.pruebas), ("pruebas ausentes", set(self.pruebas)-vistas))


def preparar_ataque(archivo, raiz, catalogo):
    raiz = Path(raiz).resolve()
    archivo = Path(archivo).resolve()
    plan = json.loads(archivo.read_text(encoding="utf-8"))
    version = plan["version"]
    salida = {nombre: [] for nombre in COLUMNAS}
    salida["ataque_versiones"].append(
        (version, plan["registro"], huella(archivo), plan["descripcion"]))
    # Las claves del catálogo permiten comparar la edición local con la canónica.
    # La fuente versionada es el único origen de las altas suplementarias.
    hasta = plan["ultimo_id"]
    altas = {fila[1]: fila for fila in filas_catalogo(catalogo) if fila[0] <= hasta}
    exigir(len(altas) == hasta-catalogo["base_filas"], "El catálogo del cruce está incompleto")
    salida["ataque_suplemento"] = [(version,)+f for f in altas.values() if f[0] > plan["base_local"]]
    exigir(len(plan["metodos"]) == 15, "Inventario de métodos")
    salida["ataque_metodos"] = [(version, i, m) for i, m in enumerate(plan["metodos"], 1)]
    for ruta, sha in plan["insumos"].items():
        exigir(huella(fuente(raiz, ruta)) == sha, ("insumo", ruta))
    fichas, pruebas, enlaces = [], {}, set()
    for lote, cfg in plan["lotes"].items():
        ruta = fuente(raiz, cfg["archivo"])
        exigir(huella(ruta) == cfg["sha256"], ("huella de lote", lote))
        fichas.append((version, lote, ruta, cfg))
        salida["ataque_lotes"].append((version, lote, cfg["poblacion"], cfg["archivo"],
                                        cfg["sha256"], cfg["casos"], cfg["pruebas"]))
        for item in cfg["lecturas"]:
            m, nombre, tipo, par, veredictos = (item[c] for c in
                ("metodo", "prueba", "dominio", "parametros", "veredictos"))
            ley = item.get("ley", "Determinista")
            camino = item.get("ruta", cfg["ruta"])
            fuente(raiz, camino)
            mapa = item.get("mapa", plan["mapa"])
            evidencia = item.get("evidencia", "Cálculo exacto finito")
            salida["ataque_pruebas"].append(
                (version, lote, m, nombre, mapa, tipo, par, ley, evidencia, camino))
            pruebas[lote, m, nombre] = tipo, set(veredictos)
            for clave, uso in item.get("referencias", {}).items():
                enlaces.add(clave)
                salida["ataque_enlaces"].append((version, lote, m, nombre, clave, uso))
    for clave in sorted(enlaces):
        h = hashlib.sha256(texto(altas[clave][1:]).encode()).hexdigest()
        exigir(plan["huellas_claves"].get(clave) == h, ("alta cambiada", clave))
        salida["ataque_referencias"].append((version, clave, h))
    for fila in plan["resultados"]:
        fuente(raiz, fila[-1])
        salida["ataque_resultados"].append((version, *fila))
    salida["ataque_casos"] = Lectura(fichas, pruebas, True)
    salida["ataque_combinado"] = Lectura(fichas, pruebas, False)
    esquema = (CARPETA/"esquema.sql").read_text(encoding="utf-8")
    return "\n"+esquema, {k: (COLUMNAS[k].split(), filas) for k, filas in salida.items()}


def igualar(esperadas, leidas, tabla):
    for numero, (a, b) in enumerate(zip_longest(esperadas, leidas), 1):
        exigir(a == b, ("contenido distinto", tabla, numero))


def cotejar(db, tablas, catalogo, version, hasta):
    for tabla, (columnas, filas) in tablas.items():
        lectura = db.execute(f"SELECT {','.join(columnas)} FROM {tabla} WHERE version=? ORDER BY rowid",
                             (version,))
        igualar(filas, lectura, tabla)
    claves = db.execute(
        "SELECT id,"+",".join(CAMPOS)+" FROM ataque_catalogo "
        "WHERE id BETWEEN ? AND ? ORDER BY id", (catalogo["base_filas"]+1, hasta))
    igualar((r for r in filas_catalogo(catalogo) if r[0] <= hasta), claves, "ataque_catalogo")
    exigir(db.execute("SELECT count(*) FROM ataque_cruce WHERE version=?", (version,)).fetchone()
           == (6800,), "El cruce no conserva los padres")
    exigir(db.execute("SELECT count(*), count(DISTINCT padre) FROM ataque_por_padre WHERE version=?",
                      (version,)).fetchone() == (6800, 6800), "Mapa por padre incompleto")
    cantidades = db.execute(
        "SELECT lote,count(*),count(DISTINCT padre) FROM ataque_identidades WHERE version=? "
        "AND typeof(t0)='text' AND typeof(x)='text' AND typeof(y)='text' GROUP BY lote ORDER BY lote",
        (version,)).fetchall()
    exigir(cantidades == [("cinco", 34000, 6800), ("plantillas", 20400, 6800)],
           ("Identidades ausentes", cantidades))
    exigir(db.execute("PRAGMA foreign_key_check").fetchone() is None, "Clave ajena incumplida")


def instalar(base, raiz, verificar=False):
    raiz = raiz.resolve()
    catalogo = json.loads((raiz/"depuracion/coherencia20260913/registro.json").read_text(encoding="utf-8"))
    archivo = fuente(raiz, "depuracion/coherencia20260913/"+catalogo["ataque_combinado"])
    configuracion = json.loads(archivo.read_text(encoding="utf-8"))
    version = configuracion["version"]
    esquema, tablas = preparar_ataque(archivo, raiz, catalogo)
    modo = "ro" if verificar else "rw"
    db = sqlite3.connect(base.resolve().as_uri()+"?mode="+modo, uri=True, timeout=10)
    try:
        db.execute("PRAGMA foreign_keys=ON")
        if verificar:
            db.execute("BEGIN")
        else:
            db.executescript("BEGIN IMMEDIATE;\n"+esquema)
        nueva = db.execute("SELECT 1 FROM ataque_versiones WHERE version=?", (version,)).fetchone() is None
        if nueva:
            exigir(not verificar, "La base no contiene la versión solicitada")
            for tabla, (columnas, filas) in tablas.items():
                marcas = ",".join("?" for _ in columnas)
                db.executemany(f"INSERT INTO {tabla} ({','.join(columnas)}) VALUES ({marcas})", filas)
        cotejar(db, tablas, catalogo, version, configuracion["ultimo_id"])
        if nueva:
            db.commit()
        else:
            db.rollback()
        print("Versión", version, "instalada" if nueva else "verificada sin cambios")
    finally:
        if db.in_transaction:
            db.rollback()
        db.close()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--base", type=Path, required=True, help="SQLite existente, nunca se reemplaza")
    p.add_argument("--raiz", type=Path, required=True)
    p.add_argument("--verificar", action="store_true", help="abrir sólo para lectura")
    args = p.parse_args()
    instalar(args.base, args.raiz, args.verificar)
