"""Cotejo del libro de trabajos, núcleo Lean y conexión con la fase 4.

Necesita cycles/ de la revisión indicada y las bibliotecas ya construidas.
El archivo jobs.csv registra un cálculo externo que aquí no se repite.
"""

import argparse
from graphlib import TopologicalSorter
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


BASE = Path(__file__).resolve().parent.parent
REVISION = "d104e8cc9b8bd33614faaa736a50347ec5e76ca7"
HUELLA = "097e61e104a3c54eaecdb87fb5d15cf0cf7ac1dc004a51a90ed4b0c0545e5225"
FIJOS = {
    "check.py": "c27623f98afd139c10cecf5e231e8edb2ae0dae4d9f4ad4321700d0e8d51b81b",
    "jobs.csv": "8a7b3daa0cdebfbed97d9c42583fff88701721e4fa1d97973772a5f9aba37584",
    "lengths.csv": "6db85cd68afe385ceee3198fc6e5c5fa8707d910bf264cd769ff6c6ecc9a7fdf",
    "receipt.json": "6acc5a8de2d6c0314ef8593786514e042588c971a4a63f35b5d12eaddcb75cd1",
    "proof/lean-toolchain": "8dc8d6f560141069d9073e370611716ef77ada0da8ffa37e2149f44b2e63ac7a",
}
PREVIOS = """
ColaCeros DescensosPiloto PlazoPiloto CasillasAbiertas DescensosPadres
EscalonPadres PlazoPadres ImparesSocio CentroSocio CitasProporcionales
CuentaRamas Mayoria LeyMayoritaria PesosDistintos SeparacionPesos LeyConjunta
""".split()
NUEVOS = """
PrecioVisitante RelojesCercanos PendienteCercana PotenciasCercanas RelojInverso
ConexionCiclos BloqueDeCiclos FechasDeControl EntreFechas EntradaAlta PrecioAbierto
EncuentroAbierto BandaDeRelojes PendienteAbierta CuatrocientasFechas EncuentrosDePadres
""".split()
CITAS = """
Collatz.cycle_length PrecioVisitante.tension PrecioVisitante.tope
PrecioVisitante.cita PrecioVisitante.tarde PrecioVisitante.iguales
ConexionCiclos.clasico ConexionCiclos.distancia ConexionCiclos.bloque_largo
CotaAbierta.entero CotaAbierta.minimo CotaAbierta.lineal
ConexionCiclos.horizonte ConexionCiclos.convenio ConexionCiclos.largo ConexionCiclos.corto
""".split()


def exige(condicion, aviso):
    if not condicion:
        raise ValueError(aviso)


def ejecutar(comando, carpeta):
    salida = subprocess.run(comando, cwd=carpeta, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    exige(salida.returncode == 0, salida.stdout[:3000])
    return salida.stdout


def revisar(ciclos):
    for nombre, huella in FIJOS.items():
        exige(sha256((ciclos / nombre).read_bytes()).hexdigest() == huella, nombre)
    prueba = ciclos / "proof"
    rutas = sorted([ciclos / "CycleBound.lean", *prueba.glob("*.lean"),
                    *(prueba / "src").glob("*.lean")])
    lineas = "".join(sha256(p.read_bytes()).hexdigest() + "  " +
                     p.relative_to(ciclos).as_posix() + "\n" for p in rutas)
    exige(len(rutas) == 170 and sha256(lineas.encode()).hexdigest() == HUELLA, "fuentes")
    recibo = ejecutar([sys.executable, "-B", "-I", "check.py"], ciclos)
    return rutas, recibo


def ordenar(rutas):
    ficheros = {p.stem: p for p in rutas}
    grafo = {}
    for p in rutas:
        modulos = re.findall(r"^import (\S+)", p.read_text(), re.M)
        grafo[p.stem] = [m for m in modulos if m != "Std" and not m.startswith("Mathlib.")]
    orden = list(TopologicalSorter(grafo).static_order())
    exige(len(rutas) == len(orden) == len(ficheros), "dependencias")
    return [ficheros[m] for m in orden]


def compilar(fichero, carpeta):
    nombre = fichero.stem
    shutil.copyfile(fichero, carpeta / fichero.name)
    texto = ejecutar(["lean", "-j1", "-s", "131072", "-DautoImplicit=false",
                      "-o", nombre + ".olean", fichero.name], carpeta)
    (carpeta / (nombre + ".log")).write_text(texto)
    patron = re.compile(r"^'[^']+' (?:does not depend on any axioms|"
                        r"depends on axioms: \[([^\]]+)\])\n?", re.M)
    consultas = patron.findall(texto)
    total = len(re.findall(r"^#print axioms ", fichero.read_text(), re.M))
    exige(len(consultas) == total and not patron.sub("", texto).strip(), nombre)
    for consulta in consultas:
        if consulta:
            exige(set(re.split(r",\s*", consulta)) <=
                  {"propext", "Classical.choice", "Quot.sound"}, nombre + " " + consulta)
    return total, texto


def reproducir(carpeta, nombres):
    for nombre in nombres:
        texto = ejecutar(["leanchecker", "-v", nombre], carpeta)
        exige(texto.strip() == "replaying " + nombre, texto)


def versionar(destino, nombre, texto):
    (destino / nombre).write_text(texto)
    previo = BASE / "evidencia" / nombre
    if previo.exists():
        exige(texto == previo.read_text(), nombre + " difiere del registro")
    else:
        print("Informe generado en", destino / nombre, flush=True)


def principal():
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--ciclos", required=True, type=Path)
    opciones.add_argument("--biblioteca", type=Path)
    opciones.add_argument("--externo", type=Path)
    opciones.add_argument("--local", type=Path)
    opciones.add_argument("--destino", type=Path)
    opciones.add_argument("--solo-recibo", action="store_true")
    args = opciones.parse_args()
    rutas, recibo = revisar(args.ciclos.resolve())
    print(recibo, flush=True)
    if args.solo_recibo:
        return
    exige(all((args.biblioteca, args.externo, args.local, args.destino)),
          "Se necesitan la biblioteca, los dos directorios de fase 3 y un destino nuevo")
    carpeta = args.destino.resolve()
    carpeta.mkdir(parents=True, exist_ok=False)
    biblioteca = str(args.biblioteca.resolve())
    os.environ.update(ELAN_TOOLCHAIN="leanprover/lean4:v4.35.0-rc2", LEAN_NUM_THREADS="1",
                      LEAN_NAT_MAX_SIZE="268435456",
                      LEAN_PATH=os.pathsep.join((str(carpeta), biblioteca)))
    version = ejecutar(["lean", "--version"], carpeta)
    informe = [version, REVISION + "\n", recibo]
    consultas = 0
    for indice, fichero in enumerate(ordenar(rutas), 1):
        print(indice, fichero.stem, flush=True)
        cuenta, texto = compilar(fichero, carpeta)
        consultas += cuenta
        if fichero.stem in ("CycleResult", "CycleCandidates"):
            informe.append(texto)
    exige(consultas == 922, "consultas en cycles")
    informe += [f"170 módulos externos, {consultas} consultas, SHA-256 {HUELLA}\n"]
    reproducir(carpeta, ["CycleResult", "CycleCandidates"])
    os.environ["LEAN_PATH"] = os.pathsep.join((str(carpeta), str(args.local.resolve()),
                                                str(args.externo.resolve()), biblioteca))
    totales = [0, 0]
    for nombre in PREVIOS + NUEVOS:
        print(nombre, flush=True)
        cuenta, texto = compilar(BASE / "lean" / (nombre + ".lean"), carpeta)
        totales[int(nombre in NUEVOS)] += cuenta
        if nombre in NUEVOS:
            informe.append(texto)
    reproducir(carpeta, NUEVOS)
    informe += [f"Fase 4, {len(PREVIOS)} módulos previos y {totales[0]} consultas\n",
                f"Fase 4, {len(NUEVOS)} módulos nuevos y {totales[1]} consultas\n",
                "leanchecker -v en CycleResult, CycleCandidates y cada módulo nuevo\n"]
    enunciados = carpeta / "EnunciadosCiclos.lean"
    enunciados.write_text("import EncuentrosDePadres\n" +
                          "".join("#check " + n + "\n" for n in CITAS))
    firmas = ejecutar(["lean", "-j1", "-s", "131072", "-DautoImplicit=false",
                       enunciados.name], carpeta)
    versionar(carpeta, "ciclosAxiomas.txt", "".join(informe))
    versionar(carpeta, "ciclosEnunciados.txt", firmas)
    print("Compilación y cotejo terminados", flush=True)


if __name__ == "__main__":
    principal()
