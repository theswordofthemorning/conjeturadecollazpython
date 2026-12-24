"""Reproduce las pruebas de cruces/ usando la base local y el enlace con Banthia.

--recibo revisa fuentes y consultas sin ejecutar Lean. Para recompilar se usa
lake env, con --objetos de CodexBVerificar y --externos de CodexBBanthia.
"""
import argparse
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

CARPETA = Path(__file__).resolve().parent
B = CARPETA.parent
BASE = runpy.run_path(str(CARPETA / "CodexBVerificar.py"))
HUELLA, IMPORTS = BASE["huella"], BASE["IMPORTS"]
ORIGEN = B.parents[1] / "depuracion/zorro20261213/victus2_20261218/lean"
RECIBO = B / "evidencia/CodexBCrucesFase5.txt"
CONSULTA = re.compile(r"(?m)^\s*#print axioms\s+([^\s]+)\s*$")
AXIOMAS = re.compile(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)")
IMPORTAR = b"""import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
"""


def entradas():
    previos, _ = BASE["fuentes"]()
    previos["CodexBClaseComun"] = (B / "puente/CodexBClaseComun.lean").read_bytes()
    originales, ajustadas = {}, {}
    for m, antes, despues in [("Frontera", b"import Masas\n", IMPORTAR),
                              ("Series", b"import Frontera\n", b"import CodexBFrontera\n")]:
        datos = (ORIGEN / (m + ".lean")).read_bytes()
        if not datos.startswith(antes):
            raise ValueError("Revisar importaciones en " + m)
        originales[m] = datos
        ajustadas["CodexB" + m] = despues + datos[len(antes):]
    gao = runpy.run_path(str(CARPETA / "CodexBGaoLocal.py"))["gao"]
    orig_gao, copias_gao = gao(IMPORTS)
    originales.update(orig_gao)
    ajustadas.update(copias_gao)
    # Rama impar C03. Sólo se adaptan tres nombres y una consulta.
    for m in ("AlturaVecinas", "RamaImpar", "RamaCortes", "RamaControl", "RamaFamilias",
              "RamaAfin", "RamaSalida", "RamaLotes", "RamaFinal"):
        datos = (ORIGEN.parents[1] / (m + ".lean")).read_bytes()
        originales[m] = datos
        for antes, despues in [(b"if_pos", b"ite_eq_left"), (b"if_neg", b"ite_eq_right"),
                               (b"if_false", b"ite_false")]:
            datos = datos.replace(antes, despues)
        if m == "RamaCortes":
            if CONSULTA.search(datos.decode()):
                raise ValueError("Revisar consultas en RamaCortes")
            datos += b"\n#print axioms RamaImpar.hoja\n"
        ajustadas[m] = datos
    # Las pruebas de conos usan las dos definiciones de Semillas y Copa.
    # La parte del índice sobre las bandas de la clase 11 no interviene.
    zorro = ORIGEN.parents[1]
    for m in ("Copa", "SemillasBanda", "ConosEscalas", "EntradasConos", "MinimoConos",
              "PesosConos", "FilasConos", "RaicesConos", "UniformeConos"):
        ruta = zorro.parent / "raton20261212" if m == "Copa" else zorro
        datos = (ruta / (m + ".lean")).read_bytes()
        if m in originales or m in ajustadas or m in previos:
            raise ValueError("Nombre duplicado en los conos " + m)
        originales[m] = datos
        if m == "SemillasBanda":
            antes = b"import IndiceOnce\n\nnamespace IndiceOnce.Semillas\nopen Salidas Copa Banda"
            if datos.count(antes) != 1:
                raise ValueError("Revisar importaciones de SemillasBanda")
            datos = datos.replace(antes, b"import Copa\n\nnamespace IndiceOnce.Semillas\nopen Salidas Copa")
        ajustadas[m] = datos
    propios = {p.stem: p.read_bytes() for p in (B / "cruces").glob("CodexB*.lean")}
    if not propios or propios.keys() & ajustadas.keys() or (propios | ajustadas).keys() & previos.keys():
        raise ValueError("Faltan fuentes o hay nombres duplicados")
    orden, pila, necesarios = {}, set(), {}
    disponibles = propios | ajustadas

    def agregar(m):
        if m in orden or m in necesarios:
            return
        if m in pila:
            raise ValueError("Ciclo de dependencias en " + m)
        pila.add(m)
        if m in previos:
            necesarios[m] = previos[m]
            return
        datos = disponibles[m].decode("utf-8")
        if re.search(r"\b(axiom|sorry|sorryAx|admit|native_decide)\b", datos):
            raise ValueError("Declaración no admitida en " + m)
        for nombre in IMPORTS.findall(datos):
            if nombre.split(".")[0] not in {"Mathlib", "Lean", "Std", "Init", "Batteries"}:
                agregar(nombre)
        orden[m] = disponibles[m]

    for m in sorted(disponibles):
        agregar(m)
    return originales, necesarios, orden, propios


def declaraciones(datos, salida):
    nombres = CONSULTA.findall(datos.decode("utf-8"))
    registros = []
    # Lean a veces corta la lista de axiomas tras una coma. Se normaliza
    # sólo ese salto, conservando los nombres y el filtro de permitidos.
    for linea in re.sub(r",\r?\n[ \t]+", ", ", salida).splitlines():
        match = AXIOMAS.fullmatch(linea)
        if match:
            decl, axiomas = match.groups()
            if axiomas and not set(axiomas.split(", ")) <= BASE["PERMITIDOS"]:
                raise ValueError(linea)
            registros.append((decl, linea))
    if not nombres or len(registros) != len(nombres):
        raise ValueError("Consultas incompletas\n" + salida[:2000])
    for nombre, (decl, _) in zip(nombres, registros):
        if decl != nombre and not decl.endswith("." + nombre):
            raise ValueError((nombre, decl))
    return [l for _, l in registros]


def encabezado(originales, necesarios):
    for tipo, grupo in [("Original", originales), ("Dependencia", necesarios)]:
        for m, datos in sorted(grupo.items()):
            yield f"{tipo} {m} {HUELLA(datos)}"


def totales(orden, propios):
    n = sum(len(CONSULTA.findall(d.decode("utf-8"))) for d in propios.values())
    return f"Verificados {len(propios)} propios con {n} consultas y {len(orden)-len(propios)} auxiliares"


def revisar(originales, necesarios, orden, propios):
    lineas = iter(RECIBO.read_text().splitlines())
    if not next(lineas).startswith("Lean (version 4.35.0-rc2,"):
        raise ValueError("Versión de Lean")
    for s in encabezado(originales, necesarios):
        if s != next(lineas):
            raise ValueError("Revisar " + s)
    for m, datos in orden.items():
        if next(lineas) != m + " " + HUELLA(datos) or next(lineas) != "replaying " + m:
            raise ValueError("Revisar " + m)
        n = len(CONSULTA.findall(datos.decode("utf-8")))
        declaraciones(datos, "\n".join(next(lineas) for _ in range(n)))
    if list(lineas) != [totales(orden, propios)]:
        raise ValueError("Revisar totales")
    print("Recibo y fuentes conformes.", totales(orden, propios))


def compilar(originales, necesarios, orden, propios, args, carpeta):
    objetos = [p.resolve() for p in args.objetos]
    externos = args.externos.resolve()
    for m, datos in necesarios.items():
        lugares = [externos] if m == "CodexBClaseComun" else objetos
        p = next((p for p in lugares if (p / (m + ".lean")).exists()), None)
        if p is None or (p / (m + ".lean")).read_bytes() != datos:
            raise ValueError("Falta la fuente previa exacta de " + m)
        if not ((externos / "lib" if p == externos else p) / (m + ".olean")).exists():
            raise ValueError("Falta el objeto de " + m)
    entorno = os.environ.copy()
    caminos = [carpeta, externos / "lib"] + objetos + [
        Path(s).resolve() for s in entorno.get("LEAN_PATH", "").split(os.pathsep) if s]
    entorno.update(LEAN_PATH=os.pathsep.join(map(str, caminos)),
                   ELAN_TOOLCHAIN="leanprover/lean4:v4.35.0-rc2",
                   LEAN_NUM_THREADS="2", LEAN_NAT_MAX_SIZE="268435456")

    def ejecutar(*orden):
        r = BASE["ejecutar"](list(orden), carpeta, entorno)
        if "warning:" in r:
            raise RuntimeError(r)
        return r

    version = ejecutar("lean", "--version")
    if "4.35.0-rc2" not in version:
        raise ValueError(version)
    print(version)
    print(*encabezado(originales, necesarios), sep="\n", flush=True)
    for m, datos in orden.items():
        (carpeta / (m + ".lean")).write_bytes(datos)
        r = ejecutar("lean", "-j2", "-s131072", "-DautoImplicit=false",
                     "-o", m + ".olean", m + ".lean")
        recibos = declaraciones(datos, r)
        rep = ejecutar("leanchecker", "-v", m)
        if rep != "replaying " + m:
            raise ValueError(rep)
        print(m, HUELLA(datos))
        print(rep, *recibos, sep="\n", flush=True)
    print(totales(orden, propios))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--recibo", action="store_true")
    parser.add_argument("--objetos", action="append", type=Path)
    parser.add_argument("--externos", type=Path)
    args = parser.parse_args()
    for programa in ("CodexBCopiasV.py", "CodexBInversasSiete.py"):
        subprocess.run([sys.executable, "-I", "-B", str(CARPETA / programa)],
                       check=True, stdout=subprocess.DEVNULL)
    conjunto = entradas()
    if args.recibo:
        revisar(*conjunto)
        return
    if not args.objetos or not args.externos:
        parser.error("Se necesitan --objetos y --externos para compilar")
    with tempfile.TemporaryDirectory(prefix="CodexBCruces-") as d:
        compilar(*conjunto, args, Path(d).resolve())


if __name__ == "__main__":
    main()
