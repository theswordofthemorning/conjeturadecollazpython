"""Verifica por separado la conexión con la densidad común del laboratorio.
Se necesita el tar.gz de la revisión fijada y los objetos de CodexBVerificar.
Los módulos externos se aceptan solo si coinciden con las huellas de fase 3.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from functools import cache
import hashlib
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tarfile

BASE = Path(__file__).resolve().parents[1]
FUENTES = BASE.parents[1] / "depuracion/zorro20261213/cruce20261218/banthia"
REV = "13d5a77337e26bec24e11c0b70c441deddf3a15c"
CABECERA = "collatz-density-local-" + REV + "/"
IMP = re.compile(r"(?m)^\s*(?:(?:public|meta|private|all)\s+)*import\s+(?:all\s+)?([\w.]+)")
OPCIONES = ["-j1", "-s131072", "-DElab.async=false", "-Dpp.unicode.fun=true",
            "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3",
            "-Dweak.linter.mathlibStandardSet=true"]


def huella(datos):
    return hashlib.sha256(datos).hexdigest()


def leer(archivo):
    registro = {p: h for h, p in (s.split() for s in
                (FUENTES / "fuentes.sha256").read_text().splitlines())}
    for etiqueta in ["LICENSE", "NOTICE"]:
        registro[etiqueta] = huella((FUENTES / etiqueta).read_bytes())
    resultado = {}
    with tarfile.open(archivo, "r|gz") as tar:
        for f in tar:
            if not f.name.startswith(CABECERA):
                continue
            ruta = f.name[len(CABECERA):]
            if ruta not in registro:
                continue
            if not f.isfile() or ruta in resultado:
                raise ValueError("Elemento inesperado " + ruta)
            datos = tar.extractfile(f).read()
            if huella(datos) != registro[ruta]:
                raise ValueError("Huella distinta en " + ruta)
            resultado[ruta] = datos
    if registro.keys() != resultado.keys():
        raise ValueError("Faltan archivos " + str(sorted(registro.keys()-resultado.keys())[:8]))
    print("Revisión", REV, flush=True)
    print("Manifiesto", huella((FUENTES / "fuentes.sha256").read_bytes()), flush=True)
    print("Huellas externas conformes", len(registro)-2, "y LICENSE, NOTICE", flush=True)
    return {s[:-5].replace("/", "."): datos for s, datos in resultado.items()
            if s.endswith(".lean")}


def codigo(datos):
    s = datos.decode("utf8")
    while "/-" in s:
        nuevo = re.sub(r"/-((?!/-|-/)[\s\S])*?-/", "", s)
        if nuevo == s:
            break
        s = nuevo
    return s


def imports(datos):
    return set(IMP.findall(codigo(datos)))


def ruta(m, ext):
    if not re.fullmatch(r"\w+(\.\w+)*", m):
        raise ValueError("Nombre inesperado " + m)
    return Path(m.replace(".", "/") + ext)


def dependencias(datos, raices):
    grafo = {}
    cola = list(raices)
    while cola:
        m = cola.pop()
        if m in grafo:
            continue
        usados = imports(datos[m])
        extranos = {s for s in usados if s not in datos and
                    s.split(".")[0] not in {"Mathlib", "Lean", "Init", "Std", "Batteries", "Qq", "Aesop"}}
        if extranos:
            raise ValueError("Dependencias sin identificar en " + m + " " + str(extranos))
        grafo[m] = usados & datos.keys()
        cola.extend(grafo[m])
    return grafo



RAIZ = "Level.Descent.Landings.MeetingLaw"
FINAL = "CodexBClaseComun"


def entorno(objetos, locales=None):
    lista = [str(objetos.resolve())]
    if locales is not None:
        lista.append(str(locales.resolve()))
    lista.extend(str(Path(x).resolve()) for x in os.environ["LEAN_PATH"].split(os.pathsep) if x)
    return dict(os.environ, LEAN_PATH=os.pathsep.join(lista), LEAN_NUM_THREADS="1",
                ELAN_TOOLCHAIN="leanprover/lean4:v4.35.0-rc2", LEAN_NAT_MAX_SIZE="268435456")


def cadena(arg, datos, grafo):
    carpeta = arg.guardar.resolve()
    objeto, origen = carpeta / "lib", carpeta / "src"
    log = carpeta / "log"
    for lugar in [objeto, origen, log]:
        lugar.mkdir(parents=True, exist_ok=True)
    env = entorno(objeto)
    version = subprocess.check_output(["lean", "--version"], env=env, text=True)
    if "4.35.0-rc2" not in version:
        raise ValueError(version)
    print(version.strip(), flush=True)
    print("Raíz externa", RAIZ, "módulos requeridos", len(grafo), flush=True)
    posteriores = {m: set() for m in grafo}
    for m in grafo:
        src = origen / ruta(m, ".lean")
        src.parent.mkdir(parents=True, exist_ok=True)
        h = datos[m]
        if re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|run_cmd)\b|#eval|IO\.Process|IO\.FS", codigo(h)):
            raise ValueError("Revisar antes de continuar " + m)
        if src.exists():
            if src.read_bytes() != h:
                raise ValueError("Copia previa diferente " + m)
        else:
            src.write_bytes(h)
        for p in grafo[m]:
            posteriores[p].add(m)

    @cache
    def altura(m):
        return 1 + max((altura(z) for z in posteriores[m]), default=0)

    def completar(m):
        salida = log / (m + ".txt")
        destino = objeto / ruta(m, ".olean")
        destino.parent.mkdir(exist_ok=True, parents=True)
        recibo = log / (m + ".ok")
        if recibo.exists() and destino.exists() and huella(destino.read_bytes()) == recibo.read_text():
            return
        comando = ["lean", *OPCIONES, "-o", str(destino), str(ruta(m, ".lean"))]
        with salida.open("w") as f:
            resultado = subprocess.run(comando, cwd=origen, env=env, stdout=f, stderr=subprocess.STDOUT)
        texto = salida.read_text()
        if resultado.returncode or re.search(r"sorryAx|uses .sorry.|error:|ofReduceBool|ofReduceNat", texto):
            raise RuntimeError(m + "\n" + texto[-2400:])
        recibo.write_text(huella(destino.read_bytes()))

    pendientes = set(grafo)
    terminados = set()
    activos = {}
    with ThreadPoolExecutor(arg.trabajos) as grupo:
        while pendientes or activos:
            listos = sorted((m for m in pendientes if grafo[m] <= terminados),
                            key=lambda m: (-altura(m), -len(posteriores[m]), m))
            for m in listos[:arg.trabajos-len(activos)]:
                pendientes.remove(m)
                activos[grupo.submit(completar, m)] = m
            if not activos:
                raise RuntimeError("Importaciones circulares")
            for tarea in wait(activos, return_when=FIRST_COMPLETED)[0]:
                tarea.result()
                terminados.add(activos.pop(tarea))
                if len(terminados)%40 == 0 or len(terminados) == len(grafo):
                    print(len(terminados), "/", len(grafo), file=sys.stderr, flush=True)
    print("Compilaciones externas validadas", len(terminados), flush=True)


def enlace(arg):
    carpeta = arg.guardar.resolve()
    objetos = carpeta / "lib"
    locales = arg.locales.resolve()
    for modulo in ("CodexBLeyClase", "CodexBLeyTriple"):
        if not (locales / (modulo+".olean")).exists():
            raise ValueError("Falta la compilación local de " + modulo)
    env = entorno(objetos, locales)
    nuevo = (BASE / "puente" / (FINAL+".lean")).read_bytes()
    auditoria = runpy.run_path(str(BASE / "control/CodexBVerificar.py"))
    ejecutar = auditoria["ejecutar"]
    esperados = len(re.findall(rb"(?m)^\s*#print axioms\b", nuevo))
    if not esperados or re.search(rb"\b(sorry|admit|sorryAx|native_decide|axiom)\b", nuevo):
        raise ValueError("Revisar el enlace")
    (carpeta / (FINAL+".lean")).write_bytes(nuevo)
    registro = ejecutar(["lean", "-j1", "-s131072", "-DautoImplicit=false",
                          "-o", str(objetos/(FINAL+".olean")), FINAL+".lean"], carpeta, env)
    recibos = [s for s in registro.splitlines() if "depends on axioms:" in s]
    if len(recibos) != esperados or "warning:" in registro:
        raise ValueError(registro)
    for s in recibos:
        nombres = set(s.split("depends on axioms: [")[-1].rstrip("]").split(", "))
        if not nombres <= auditoria["PERMITIDOS"]:
            raise ValueError(s)
    salida = ejecutar(["leanchecker", "-v", FINAL], carpeta, env)
    if "replaying " + FINAL not in salida:
        raise ValueError(salida)
    print(FINAL, huella(nuevo))
    print(registro)
    print(salida)
    print("Enlace validado", len(recibos), "consultas")


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archivo", type=Path, required=True)
    p.add_argument("--guardar", type=Path, required=True)
    p.add_argument("--locales", type=Path, help="Carpeta de --guardar de CodexBVerificar")
    p.add_argument("--trabajos", type=int, default=3)
    args = p.parse_args()
    if args.trabajos < 1:
        raise ValueError("Se necesita al menos un proceso")
    datos = leer(args.archivo)
    grafo = dependencias(datos, [RAIZ])
    cadena(args, datos, grafo)
    if args.locales:
        enlace(args)


if __name__ == "__main__":
    principal()

