"""Verifica la conservación del catálogo previo y la regeneración del cruce."""

import argparse
from contextlib import closing
from pathlib import Path
import runpy
import sqlite3
import tempfile
import unittest.mock


def tablas(db):
    return {k: sql for k, sql in db.execute(
        "SELECT name,sql FROM sqlite_master WHERE type='table' AND name NOT LIKE 'sqlite_%'")}


def comparar(fuente, objetivo, nombres):
    total = 0
    for tabla in sorted(nombres):
        nombre = tabla.replace('"', '""')
        orden = "id" if nombre == "ataque_catalogo" else "rowid"
        a = fuente.execute(f'SELECT * FROM "{nombre}" ORDER BY {orden}')
        b = objetivo.execute(f'SELECT * FROM "{nombre}" ORDER BY {orden}')
        while True:
            filas = a.fetchmany(2048)
            if filas != b.fetchmany(2048):
                raise ValueError(("cambio de filas", tabla))
            total += len(filas)
            if not filas:
                break
    print("Tablas idénticas", len(nombres), "filas", total)


def abrir(ruta):
    return closing(sqlite3.connect(ruta.resolve().as_uri()+"?mode=ro", uri=True))


def revisar_vistas(db, version):
    """Probar de nuevo las identidades tal como se entregan desde las vistas."""
    padres = dict(db.execute("SELECT padre,excepcion_cinco FROM ataque_por_padre WHERE version=?",
                             (version,)))
    if len(padres) != 6800:
        raise ValueError("Faltan padres")
    clases = {}
    consulta = ("SELECT lote,padre,tritos,t0,x,j,h,d,k,y,exp_y FROM ataque_identidades "
                "WHERE version=?")
    for lote, r, b, t, x, j, h, d, k, y, e in db.execute(consulta, (version,)):
        x, y, t = int(x), int(y), int(t)
        paso = 589824*3**b
        n = x+paso*j
        if not (0 <= t < 3**b and 589824*t+r == x and 0 <= j < h and 0 < y < n
                and 1 << e < h*paso and n%2 and d == 1):
            raise ValueError(("constantes", r, lote, j))
        if lote == "cinco":
            esperado = (169, 9, 102) if j%3 == padres[r] else (167, 3, 102)
        elif lote == "plantillas":
            esperado = (85, 3, 50)
        else:
            raise ValueError(("lote", lote))
        if (k, h, b) != esperado:
            raise ValueError(("relojes", r, lote, j))
        c = 1 << e
        for _ in range(k):
            if c%2:
                raise ValueError(("paridad", r, lote))
            if y%2:
                y, c = 3*y+1, 3*c
            y //= 2
            c //= 2
        if 2*y != 3*n+1 or 2*c != 3*paso*h:
            raise ValueError(("identidad", r, lote, j))
        clases.setdefault((lote, r), []).extend(range(j, 9, h))
    if len(clases) != 13600 or any(sorted(a) != list(range(9)) for a in clases.values()):
        raise ValueError("Cobertura incompleta en las vistas")
    print("Vistas correctas para los 6800 padres y las 54400 identidades")


def revisar(antes, despues, completa):
    with abrir(antes) as a, abrir(despues) as b, abrir(completa) as c:
        previas, nuevas, finales = tablas(a), tablas(b), tablas(c)
        agregadas = {t for t in nuevas if t.startswith("ataque_")}
        if set(nuevas) != set(previas) | agregadas or not agregadas:
            raise ValueError("Conjunto de tablas inesperado")
        if any(previas[t] != nuevas[t] for t in previas):
            raise ValueError("Cambió el esquema previo")
        if any(nuevas[t] != finales[t] for t in agregadas):
            raise ValueError("Difieren los esquemas del cruce")
        comparar(a, b, previas)
        comparar(b, c, agregadas)
        comparar(b, c, ["ataque_catalogo"])
        for db in (b, c):
            revisar_vistas(db, "2026-12-24-b1")
            if db.execute("PRAGMA integrity_check").fetchall() != [("ok",)]:
                raise ValueError("Integridad SQLite")
            if db.execute("PRAGMA foreign_key_check").fetchone():
                raise ValueError("Claves foráneas")
        print("Integridad y referencias correctas")


def prueba_reversion(raiz):
    """Inyectar una clave ausente después de crear la tabla, sólo en un temporal."""
    modulo = runpy.run_path(str(Path(__file__).with_name("registro.py")))
    preparar = modulo["preparar_ataque"]

    def averia(*args):
        esquema, plan = preparar(*args)
        filas = plan["ataque_enlaces"][1]
        primera = filas[0]
        filas[0] = (*primera[:-2], "clave_inexistente_prueba", primera[-1])
        return esquema, plan

    with tempfile.TemporaryDirectory() as carpeta:
        ruta = Path(carpeta)/"fallo.db"
        with closing(sqlite3.connect(ruta)) as db:
            db.executescript("CREATE TABLE control(id INTEGER); INSERT INTO control VALUES (17);")
        inicial = ruta.read_bytes()
        with unittest.mock.patch.dict(modulo["instalar"].__globals__, preparar_ataque=averia):
            try:
                modulo["instalar"](ruta, raiz)
            except sqlite3.IntegrityError as exc:
                if "FOREIGN KEY" not in str(exc):
                    raise
            else:
                raise ValueError("Se aceptó una referencia rota")
        if ruta.read_bytes() != inicial:
            raise ValueError("La transacción fallida cambió el archivo")
    print("Referencia inexistente rechazada y reversión byte a byte confirmada")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--raiz", type=Path, required=True)
    p.add_argument("--antes", type=Path)
    p.add_argument("--despues", type=Path)
    p.add_argument("--completa", type=Path)
    args = p.parse_args()
    prueba_reversion(args.raiz)
    if any((args.antes, args.despues, args.completa)):
        if not all((args.antes, args.despues, args.completa)):
            p.error("La comparación requiere --antes, --despues y --completa")
        revisar(args.antes, args.despues, args.completa)
