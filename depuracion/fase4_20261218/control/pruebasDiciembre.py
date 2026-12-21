"""Recompilar las dependencias locales y reproducir en el núcleo cada módulo indicado."""
import argparse
import os
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from ciclosBanthia import BASE, compilar, ejecutar, exige, reproducir, versionar


GRUPOS = {
    "rachas": """BasesPorCortes TramosIndependientes DobleBase SumaDeCortes
        MargenDeRachas SumaDeRachas""",
    "salidas": "PrecioDeSalida CuatroSalidas SeguirAltura EncuentroDeIguales",
    "marcas": """PalabraTrasladada SegundoCero RachaDeCorte SeparaCeros DosMarcas
        SignoDeMarcas CuentaDeMarcas""",
}


def fuente(nombre):
    return BASE/"lean"/(nombre+".lean")


def ordenar(nombres):
    orden = []

    def visitar(nombre):
        if nombre in orden:
            return
        for modulo in re.findall(r"^import (\S+)", fuente(nombre).read_text(), re.M):
            if fuente(modulo).exists():
                visitar(modulo)
        orden.append(nombre)

    for n in nombres:
        visitar(n)
    return orden


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--biblioteca", type=Path, required=True)
    parser.add_argument("--externo", type=Path, required=True)
    parser.add_argument("--local", type=Path, required=True)
    parser.add_argument("--destino", type=Path, required=True)
    parser.add_argument("--grupo", choices=GRUPOS, required=True)
    op = parser.parse_args()
    carpeta = op.destino.resolve()
    carpeta.mkdir(parents=True, exist_ok=False)
    rutas = [carpeta, op.local.resolve(), op.externo.resolve(), op.biblioteca.resolve()]
    os.environ.update(ELAN_TOOLCHAIN="leanprover/lean4:v4.35.0-rc2", LEAN_NUM_THREADS="1",
                      LEAN_NAT_MAX_SIZE="268435456", LEAN_PATH=os.pathsep.join(map(str, rutas)))
    informe = [ejecutar(["lean", "--version"], carpeta)]
    nombres = GRUPOS[op.grupo].split()
    orden = ordenar(nombres)
    consultas = [0, 0]
    teoremas = []
    for n in orden:
        print(n, flush=True)
        cuenta, texto = compilar(fuente(n), carpeta)
        consultas[int(n in nombres)] += cuenta
        if n in nombres:
            exige(cuenta > 0, n)
            informe.append(texto)
            teoremas.extend(re.findall(r"^#print axioms (\S+)", fuente(n).read_text(), re.M))
    reproducir(carpeta, nombres)
    informe += [f"Previos de fase 4, {len(orden)-len(nombres)} módulos y {consultas[0]} consultas\n",
                f"De la ficha, {len(nombres)} módulos y {consultas[1]} consultas\n",
                "leanchecker -v en " + " ".join(nombres) + "\n"]
    firmas = carpeta/"Firmas.lean"
    firmas.write_text("".join(f"import {n}\n" for n in nombres) +
                      "".join(f"#check {n}\n" for n in teoremas))
    enunciados = ejecutar(["lean", "-j1", "-s", "131072", "-DautoImplicit=false",
                          firmas.name], carpeta)
    versionar(carpeta, op.grupo+"Axiomas.txt", "".join(informe))
    versionar(carpeta, op.grupo+"Enunciados.txt", enunciados)
    print("Comprobación terminada", flush=True)


if __name__ == "__main__":
    main()
