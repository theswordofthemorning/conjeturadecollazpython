"""Contrasta salidas exactas y enlaces sin escribir en el laboratorio.
La recompilación de los teoremas se hace aparte con CodexBVerificar.py.
"""

import argparse
from collections import Counter
import csv
import hashlib
from io import StringIO
from pathlib import Path
import re
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory
from urllib.parse import unquote, urlsplit

BASE = Path(__file__).resolve().parents[1]
DATOS = BASE / "evidencia"
TAREAS = [
    ("F4104", "Cruces.csv", "--certificado"),
    ("Filas", "Filas.csv"),
    ("Filas", "Citas.csv", "--heredadas"),
    ("Techos", "Techos.csv"),
    ("Cadenas", "Cadenas.csv"),
    ("Padres", "Padres.txt", "--reserva"),
    ("Empates", "Empates.csv"),
    ("GruposPadres", "GruposPadres.txt"),
    ("Copias", "Copias.csv"),
    ("Copias", "Vuelta27.csv", "--vuelta"),
    ("Precio", "Precio.csv", "--comparar", "600000"),
    ("Criba", "Criba.csv"),
    ("Franjas", "Franjas.csv"),
    ("OrdenV", "OrdenV.csv"),
    ("OrdenV", "Par395.csv", "--caminos"),
    ("IgualdadV", "IgualdadV.csv"),
    ("IgualdadV", "TresHojas.csv", "--detalle", "76", "8"),
    ("IgualdadV", "RepartoV.csv", "--detalle", "1024", "10"),
    ("Intervalos", "Intervalos.csv"),
    ("Arcos", "Arcos.csv"),
    ("VParalela", "VParalela.csv"),
    ("ReducirV", "ReducirV.txt"),
    ("ReducirV", "ContrasteReducir.txt", "--comprobar"),
    ("FilaConcreta", "FilaConcreta.txt", "--directa"),
    ("Cancelacion17", "Cancelacion17.txt"),
    ("RecuentoDoble", "RecuentoDoble.txt"),
    ("UnionDeFiltros", "UnionDeFiltros.txt"),
    ("VeintePatrones", "VeintePatrones.txt"),
    ("RedDieciseis", "RedDieciseis.txt"),
    ("TablaDeCortes", "TablaDeCortes.txt"),
    ("UmbralExacto", "UmbralExacto.txt"),
    ("ControlDistancia", "ControlDistancia.txt"),
    ("Dieciocho", "Dieciocho.txt"),
    ("ClasesCriticas", "ClasesCriticas.txt"),
    ("Maximos", "Maximos.txt"),
    ("Expansion", "Expansion.txt"),
    ("Rodeos", "Rodeos.txt"),
    ("Impares", "Impares.txt"),
    ("Aislados", "Aislados.txt"),
    ("Parejas", "Parejas.txt"),
    ("Veintisiete", "Veintisiete.txt"),
    ("SeisTablas", "SeisTablas.txt"),
    ("ContrasteDeSalidas", "ContrasteDeSalidas.txt"),
    ("DiametroProtegido", "DiametroProtegido.txt"),
    ("OnceCruces", "OnceCruces.txt"),
    ("DosCasillas", "DosCasillas.txt"),
    ("PrimeraBanda", "PrimeraBanda.txt"),
    ("Cartografia", "Cartografia.txt"),
    ("Cartografia", "Cartografia.csv", "--tabla"),
    ("ContrasteCartografia", "ContrasteCartografia.txt"),
    ("ControlDoan", "ControlDoan.txt"),
    ("Inversiones45", "Inversiones45.txt"),
    ("Inversiones45", "Inversiones45.csv", "--tabla"),
    ("Inversiones45", "ContrasteInversiones.txt", "--contraste"),
    ("LeerPareja", "LeerPareja.txt"),
    ("Afirmaciones", "Afirmaciones.txt"),
    ("PrimeraLectura", "PrimeraLectura.csv", "--tabla"),
    ("PrimeraLectura", "PrimeraLectura.txt"),
    ("RedFuncional", "RedFuncional.txt"),
    ("GradosExtremos", "GradosExtremos.txt"),
    ("PlazosDeCopias", "PlazosDeCopias.txt"),
    ("CopiasEn6800", "CopiasEn6800.txt"),
    ("QEstados", "QEstados.txt"),
    ("CincoAusencias", "CincoAusencias.txt"),
    ("FechasPorGrupo", "FechasPorGrupo.txt"),
    ("CopiaEn1808", "CopiaEn1808.txt"),
    ("CopiaEn1808", "CopiaDeUno.txt", "--destino", "1"),
    ("Ascensos", "Ascensos.txt"),
    ("VueltasDeUves", "VueltasDeUves.txt"),
    ("MezclaDeUves", "MezclaDeUves.txt"),
    ("CincoLetras", "CincoLetras.txt"),
    ("Valles", "Valles.txt"),
    ("ImitaValles", "ImitaValles.txt"),
    ("RetornosConsecutivos", "RetornosConsecutivos.txt"),
    ("TresLetras", "TresLetras.txt"),
    ("CuatroCifras", "CuatroCifras.txt"),
    ("FechaDeUnaPareja", "FechaDeUnaPareja.txt"),
    ("FechaDeUnaPareja", "FechaDeUnaPareja.csv", "--tabla"),
    ("Triangulacion", "Triangulacion.txt"),
    ("ConosFranja", "ConosFranja.txt"),
    ("DiecisieteVeinte", "DiecisieteVeinte.txt"),
    ("MargenDeSeis", "MargenDeSeis.txt"),
    ("DistanciasDelDibujo", "DistanciasDelDibujo.txt"),
    ("DosFalsasUves", "DosFalsasUves.txt"),
    ("UnBitPorRama", "UnBitPorRama.txt"),
    ("Cambios", "Cambios.txt"),
    ("Cambios", "Cambios.csv", "--tabla"),
    ("Ampliacion", "Ampliacion.txt"),
    ("FraccionDelMapa", "FraccionDelMapa.txt"),
    ("Vecinos", "Vecinos.txt"),
    ("Vecinos", "Vecinos.csv", "--tabla"),
    ("SalidasDelMapa", "SalidasDelMapa.txt"),
    ("SalidasDelMapa", "SalidasDelMapa.csv", "--tabla"),
    ("ArbolDeDiecinueve", "ArbolDeDiecinueve.txt"),
    ("PerfilesBinarios", "PerfilesBinarios.txt"),
    ("FrenteTernario", "FrenteTernario.txt"),
    ("ElViajeroDeCadaDireccion", "ElViajeroDeCadaDireccion.txt"),
    ("RecordsYVecinos", "RecordsYVecinos.txt"),
    ("PlazoEnBits", "PlazoEnBits.txt"),
    ("SietePasos", "SietePasos.txt"),
    ("Avocetas", "Avocetas.txt"),
    ("AvocetasConteos", "AvocetasConteos.txt"),
    ("AvocetasDesfases", "AvocetasDesfases.txt"),
    ("AvocetasCuatro", "AvocetasCuatro.txt"),
    ("AvocetasDoce", "AvocetasDoce.txt"),
    ("EsperaEnLaV", "EsperaEnLaV.txt"),
    ("GeneraCita", "GeneraCita.txt"),
    ("CopiaDeUnGrupo", "CopiaDeUnGrupo.txt"),
    ("RecurrenciaDeUves", "RecurrenciaDeUves.txt"),
    ("ContrasteDeMasas", "ContrasteDeMasas.txt"),
    ("MasasDePatrones", "MasasDePatrones.txt"),
    ("Patrones", "Patrones.txt"),
    ("PeriodoPropio", "PeriodoPropio.txt"),
    ("RedCorta", "RedCorta.txt"),
    ("Catorce", "Catorce.txt"),
    ("ListaCorta", "ListaCorta.txt"),
    ("ListaCorta", "RecorridoCorto.txt", "--todos", "--clasico"),
    ("ListaCorta", "RecorridoAtajos.txt", "--todos", "--clasico", "--atajos"),
    ("CadenaDeV", "CadenaDeV.txt"),
    ("CadenaDeV", "Recorrido6800.txt", "--todos", "--clasico"),
    ("Arcos", "Arcos17.lean", "--certificado", "17"),
    ("Arcos", "Arcos18.lean", "--certificado", "18"),
    ("Arcos", "HuecoDieciocho.lean", "--hueco"),
]


def controles(carpeta, rapido):
    for nombre, tabla, *opciones in TAREAS:
        if rapido and tabla in {"Recorrido6800.txt", "RedFuncional.txt", "GradosExtremos.txt",
                                "PlazosDeCopias.txt", "CopiasEn6800.txt",
                                "FechasPorGrupo.txt", "CopiaEn1808.txt", "CopiaDeUno.txt",
                                "ConosFranja.txt", "AvocetasCuatro.txt", "AvocetasDoce.txt"}:
            continue
        if rapido and opciones == ["--directa"]:
            opciones = []
        if rapido and opciones in (["--certificado"], ["--reserva"]):
            opciones = []
        destino = BASE / "lean" if tabla.endswith(".lean") else DATOS
        archivo = destino / ("CodexB" + tabla)
        esperado = archivo.read_bytes()
        if rapido and nombre == "Padres":
            esperado = esperado.split(b"\n", 1)[1]
        orden = [sys.executable, "-I", "-B", str(BASE / ("control/CodexB" + nombre + ".py"))]
        salida = subprocess.check_output(orden + opciones, cwd=carpeta)
        if salida != esperado:
            raise ValueError("Cambia la salida en " + str(archivo))
        if tabla.endswith(".csv"):
            filas = list(csv.reader(StringIO(salida.decode("utf8"))))
            if not filas or not filas[0] or any(len(f) != len(filas[0]) for f in filas):
                raise ValueError("Columnas irregulares en " + tabla)
        print("Coincide", archivo.name, hashlib.sha256(esperado).hexdigest(), flush=True)


def anclas(archivo):
    cuenta = Counter()
    for linea in archivo.read_text(encoding="utf8").splitlines():
        if not re.match(r"^#+ ", linea):
            continue
        titulo = re.sub(r"[^\w\s-]", "", linea.lstrip("# ").lower()).replace(" ", "-")
        yield titulo + ("-" + str(cuenta[titulo]) if cuenta[titulo] else "")
        cuenta[titulo] += 1


def enlaces():
    indice = runpy.run_path(str(BASE / "control/CodexBAvocetasIndice.py"))
    if indice["DESTINO"].read_bytes() != indice["generar"]().encode("utf8"):
        raise ValueError("Regenerar CodexBAvocetasIndice.md")
    vistos = set()
    problemas = []
    for archivo in sorted(BASE.glob("*.md")):
        texto = archivo.read_text(encoding="utf8")
        for bruto in re.findall(r"\]\(([^)]+)\)", texto):
            u = urlsplit(bruto)
            if u.scheme or u.netloc:
                continue
            ruta = (archivo.parent / unquote(u.path)).resolve() if u.path else archivo
            error = not ruta.exists()
            if not error and ruta.suffix.lower() == ".md" and u.fragment:
                error = unquote(u.fragment) not in set(anclas(ruta))
            if error:
                problemas.append(archivo.name + " → " + bruto)
            vistos.add((ruta, u.fragment))
    if problemas:
        raise ValueError("Enlaces sin resolver\n" + "\n".join(problemas))
    print("Enlaces internos distintos", len(vistos))


def recibo():
    archivo = DATOS / "CodexBAxiomas.txt"
    registro = archivo.read_text(encoding="utf8")
    codigo = runpy.run_path(str(BASE / "control/CodexBVerificar.py"))
    fuentes, propios = codigo["fuentes"]()
    esperado = {m: (codigo["huella"](s), str(len(re.findall(rb"(?m)^\s*#print axioms\b", s))))
                for m, s in fuentes.items()}
    patron = r"(?m)^(\w+) ([0-9a-f]{64}) (\d+)$"
    hallados = re.findall(patron, registro)
    principal = {m: (h, n) for m, h, n in hallados}
    if (len(hallados) != len(principal)
            or any(esperado.get(m) != v for m, v in principal.items())
            or codigo["huella"](codigo["SUPLEMENTO"].read_bytes()) not in registro):
        raise ValueError("El recibo no refleja las fuentes actuales")
    replay = set(re.findall(r"(?m)^replaying (\w+)$", registro))
    if replay != propios.intersection(principal):
        raise ValueError("Módulos con comprobación adicional incompleta")
    if not registro.rstrip().endswith("incluidas las dependencias " +
                                     str(sum(int(n) for _, n in principal.values()))):
        raise ValueError("Falta el total")
    print("Huellas del recibo", len(principal), "módulos, propios con leanchecker", len(replay))
    pendientes = esperado.keys() - principal.keys()
    if pendientes:
        # Los módulos posteriores al comienzo de la recompilación se
        # cotejan por separado. Esta ampliación no acredita leanchecker.
        extra = (DATOS / "CodexBCompilacion.txt").read_text(encoding="utf8")
        partes = re.findall(patron, extra)
        faltantes = {m: esperado[m] for m in pendientes}
        if (not pendientes <= propios or len(partes) != len(faltantes)
                or {m: (h, n) for m, h, n in partes} != faltantes
                or "replaying " in extra or len(replay) != 260 or len(partes) != 57):
            raise ValueError("Faltan módulos de la ampliación o cambia el corte registrado")
        lineas = extra.splitlines()
        consultas_extra = 0
        for m, h, n in partes:
            i = lineas.index(f"{m} {h} {n}") + 1
            nombres = re.findall(r"(?m)^\s*#print axioms\s+(\S+)", fuentes[m].decode())
            if len(nombres) != int(n) or len(lineas[i:i+int(n)]) != int(n):
                raise ValueError("Recuento distinto en " + m)
            for nombre, linea in zip(nombres, lineas[i:i+int(n)]):
                cabecera = "'" + nombre + "' "
                if linea == cabecera + "does not depend on any axioms":
                    continue
                a = re.fullmatch(re.escape(cabecera) + r"depends on axioms: \[(.+)\]", linea)
                if not a or not set(a.group(1).split(", ")) <= codigo["PERMITIDOS"]:
                    raise ValueError("Comprobar " + nombre + " en " + m)
            consultas_extra += int(n)
        if not extra.rstrip().endswith("en esta ampliación " + str(consultas_extra)):
            raise ValueError("Total de la ampliación incorrecto")
        print("Compilación individual", len(partes), "módulos,", consultas_extra,
              "consultas, sin segunda pasada")
    puente = (BASE / "puente/CodexBClaseComun.lean").read_bytes()
    texto = (DATOS / "CodexBDensidadComun.txt").read_text(encoding="utf8")
    consultas = len(re.findall(rb"(?m)^\s*#print axioms\b", puente))
    cfg = runpy.run_path(str(BASE / "control/CodexBBanthia.py"))
    manifiesto = (cfg["FUENTES"] / "fuentes.sha256").read_bytes()
    for frase in ["CodexBClaseComun " + codigo["huella"](puente),
                  "Revisión " + cfg["REV"], "Manifiesto " + codigo["huella"](manifiesto),
                  "replaying CodexBClaseComun", f"Enlace validado {consultas} consultas"]:
        if frase not in texto:
            raise ValueError("Falta o cambió el control externo " + frase)
    print("Huellas del enlace de densidad común", consultas, "consultas")


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--rapido", action="store_true",
                   help="omite las tablas y recorridos más costosos, incluida la tabla de nivel 20")
    p.add_argument("--solo", choices=["tablas", "enlaces", "recibo"])
    a = p.parse_args()
    if a.solo in (None, "tablas"):
        with TemporaryDirectory(prefix="CodexBControl-") as carpeta:
            controles(carpeta, a.rapido)
    if a.solo in (None, "enlaces"):
        enlaces()
    if a.solo in (None, "recibo"):
        recibo()


if __name__ == "__main__":
    principal()

