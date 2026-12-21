"""Verificación local de los archivos auxiliares de los tres depósitos de Cerdá.

El origen contiene los ficheros con su nombre de Zenodo, juntos o
en sendas carpetas con el identificador numérico del depósito.
No se descarga ni se modifica ninguno de los originales.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
import sys


BASE = Path(__file__).resolve().parent.parent
ARCHIVOS = {
    "25336329": {
        "certificado_bloques_unitarios.py": "74315824967d1d7e096ef532fb25f2f411b7f1d4c08ee5f228c5e4fcbb6c2eeb",
        "Collatz_bloques_dic.lean": "cb01c19496cf2022131e1ef460d8703d510307cf57f622732e6d28effac18036",
    },
    "25377640": {
        "lema_certificado.py": "ad458b23d6da8c63ce3fa13a39b73c6ee10337f9606b2a1023bb052233dc202c",
        "lema_pruebas.py": "bc6f18ab03250bd5d10613bf7cc0c4abb99f515dd9787f96775a3ba4136786a4",
        "Concentracion_lemas_5_1_5_3.lean": "5d2c649c4484946826d008f5cd7d2632900ef56397b2babe1c3cb9600adf4153",
        "Concentracion_prop_8_1.lean": "9de65ab7bbc6b3016539c82984fca8e3ec10a89298ae94a389204cbfeb6d4b86",
    },
    "25414143": {
        "bloques_certificado.py": "72b3fcef7982a4591e7c5d8f3e59cb0869eebdab0b836f171378ba400085c401",
        "salida_certificado.txt": "fd4fdeeb0d5a67477c3f603aa55aead7396fbed4458df6beb3465382cba83fcf",
    },
}
IMPORTAR = """Analysis.SpecialFunctions.Log.Basic Data.Nat.Choose.Factorization
NumberTheory.Padics.PadicVal.Basic Tactic.NormNum Tactic.Linarith Tactic.GCongr
Tactic.Positivity Tactic.Ring Tactic.FieldSimp Tactic.IntervalCases Tactic.Push
Tactic.Zify Tactic.Bound Analysis.Complex.ExponentialBounds Tactic.NormNum.Parity
Data.Nat.Multiplicity""".split()


def exige(bien, mensaje):
    if not bien:
        raise RuntimeError(mensaje)


def fuentes(raiz):
    leidos = {}
    for registro, tabla in ARCHIVOS.items():
        for nombre, suma in tabla.items():
            opciones = [raiz/registro/nombre, raiz/nombre, raiz/f"z{registro}_{nombre}"]
            ruta = next(p for p in opciones if p.exists())
            datos = ruta.read_bytes()
            exige(sha256(datos).hexdigest() == suma, nombre)
            leidos[nombre] = datos
    return leidos


def ejecutar(orden, salida):
    print(*orden, flush=True)
    p = subprocess.run(orden, cwd=salida, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    exige(p.returncode == 0, p.stdout.decode()[:3500])
    return p.stdout


def control_lean(leidos, destino, informe):
    compat = "MultiplicidadCerda.lean"
    leidos = {compat: (BASE/"lean"/compat).read_bytes(), **leidos}
    for nombre, datos in leidos.items():
        if not nombre.endswith(".lean"):
            continue
        if nombre == compat:
            fuente = datos
        else:
            comienzo, cuerpo = datos.split(b"\n", 1)
            exige(comienzo.strip() == b"import Mathlib", nombre)
            imports = "".join("import Mathlib."+n+"\n" for n in IMPORTAR)
            if nombre.startswith("Concentracion_lemas"):
                imports += "import MultiplicidadCerda\n"
            fuente = imports.encode()+cuerpo
        (destino/nombre).write_bytes(fuente)
        modulo = Path(nombre).stem
        texto = ejecutar(["lean", "-j1", "-s", "131072", "-o", modulo+".olean", nombre],
                         destino).decode()
        (destino/(modulo+".log")).write_text(texto)
        consultas = re.findall(r"^'.+?' depends on axioms: \[([^\]]+)\]", texto, re.M)
        exige(len(consultas) == fuente.count(b"#print axioms ") > 0, nombre)
        for consulta in consultas:
            exige(set(re.split(r",\s*", consulta)) <=
                  {"propext", "Classical.choice", "Quot.sound"}, consulta)
        mensaje = ejecutar(["leanchecker", "-v", modulo], destino).decode().strip()
        exige(mensaje == "replaying "+modulo, mensaje)
        informe.append(f"{nombre}, {len(consultas)} consultas, {mensaje}")
        informe.extend(linea for linea in texto.splitlines() if "depends on axioms" in linea)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--origen", required=True, type=Path)
    parser.add_argument("--biblioteca", required=True, type=Path)
    parser.add_argument("--destino", required=True, type=Path)
    op = parser.parse_args()
    leidos = fuentes(op.origen.resolve())
    destino = op.destino.resolve()
    destino.mkdir(parents=True, exist_ok=False)
    os.environ.update(ELAN_TOOLCHAIN="leanprover/lean4:v4.35.0-rc2", LEAN_NUM_THREADS="1",
                      LEAN_NAT_MAX_SIZE="268435456", LEAN_PATH=str(destino)+os.pathsep+
                      str(op.biblioteca.resolve()))
    informe = [ejecutar(["lean", "--version"], destino).decode().strip()]
    for nombre, datos in leidos.items():
        if nombre.endswith(".py"):
            (destino/nombre).write_bytes(datos)
            objeto = ejecutar([sys.executable, "-B", "-I", nombre], destino)
            if nombre == "bloques_certificado.py":
                exige(objeto == leidos["salida_certificado.txt"], nombre)
            if nombre == "lema_pruebas.py":
                exige(not re.search(r"fallos[^:\n]*:\s*[1-9]", objeto.decode()), nombre)
            (destino/(nombre+".log")).write_bytes(objeto)
            informe.append(nombre+" "+sha256(objeto).hexdigest())
    control_lean(leidos, destino, informe)
    texto = "\n".join(informe)+"\n"
    (destino/"cerda.txt").write_text(texto)
    original = BASE/"evidencia"/"cerda.txt"
    if original.exists():
        exige(texto == original.read_text(), "Revisar las diferencias entre informes")
    print("Cotejo completo")


if __name__ == "__main__":
    main()
