"""Reconstrucción limpia de TodoDoble o TodoBanda en una carpeta temporal."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ZORRO = Path(__file__).resolve().parent
RATON = ZORRO.parent/"raton20261212"


def tablas(directorio):
    def generar(ruta, *args):
        return subprocess.run([sys.executable, "-B", *args], cwd=ruta,
                              capture_output=True, check=True).stdout

    datos = generar(RATON, "banda_doce.py", "768", "--lean", directorio/"BandaDoce.lean",
                    "--impares", directorio/"BandaSeis.lean")
    if datos.splitlines() != (RATON/"evidencia_banda_doce.txt").read_bytes().splitlines():
        raise ValueError("Discrepancia en la banda de doce")
    generar(ZORRO, "banda_once.py", "--ruta", ".", "--destino", directorio/"TablaOnce.lean")
    generar(ZORRO, "fallo_menor.py", "--archivo", "fallo_menor_20261216.txt",
            "--destino", directorio/"TablaMenor.lean")


def comprobar(lean, hilos, destino, banda=False):
    entorno = dict(os.environ, LEAN_PATH=str(destino))
    principal = "TodoBanda" if banda else "TodoDoble"
    print(subprocess.check_output([lean, "--version"], text=True).strip(), flush=True)
    tablas(destino)
    fuentes = {}
    huella = hashlib.sha256()

    def compilar(modulo):
        if modulo in fuentes:
            return
        archivo = modulo+".lean"
        ruta = next(d/archivo for d in (ZORRO, RATON, destino) if (d/archivo).is_file())
        texto = ruta.read_text(encoding="utf-8")
        for previo in re.findall(r"^import ([a-zA-Z0-9_.]+)", texto, re.MULTILINE):
            compilar(previo)
        print(len(fuentes)+1, archivo, file=sys.stderr, flush=True)
        resultado = subprocess.run([lean, "-j"+str(hilos), "-o", destino/(modulo+".olean"),
                                   archivo], cwd=ruta.parent, env=entorno, capture_output=True,
                                   encoding="utf-8")
        salida = resultado.stdout+resultado.stderr
        if resultado.returncode or "sorryAx" in salida or "declaration uses 'sorry'" in salida:
            raise RuntimeError(archivo+"\n"+salida)
        if modulo == principal and "warning:" in salida:
            raise ValueError(salida)
        fuentes[modulo] = ruta
        huella.update((archivo+"\n"+texto+"\n").encode("utf-8"))

    compilar(principal)
    prueba = destino/"Revisar.lean"
    definiciones = ("#print TodoBanda.Resultado\n#print PrecioMinimo.Primero" if banda else
                    "#print TodoDoble.ConPlazo\n#print TodoTecho.Excursion\n#print PalabrasExcursion.Muchos")
    prueba.write_text(f"""import {principal}
#check {principal}.todo
{definiciones}
#print DosParesFinales.Primera
#print Salidas.T
#print Salidas.iterar
#print TechoTerminal.Red
#print VecinasPrefijo.Baja
#print axioms {principal}.todo
""", encoding="utf-8")
    salida = subprocess.check_output([lean, "-j"+str(hilos), prueba.name], cwd=destino,
                                     env=entorno, encoding="utf-8")
    if (f"'{principal}.todo' depends on axioms: [propext, Classical.choice, Quot.sound]" not in salida
            or "sorryAx" in salida or "warning:" in salida):
        raise ValueError(salida)
    print("Módulos compilados desde cero", len(fuentes))
    print("SHA-256 de los nombres y fuentes en orden de compilación", huella.hexdigest())
    print(salida.rstrip())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--hilos", type=int, required=True)
    parser.add_argument("--banda", action="store_true", help="Incluir precio mínimo y pico acotado")
    args = parser.parse_args()
    if not args.lean.is_file() or args.hilos < 1:
        parser.error("Indicar ruta de Lean y número positivo de hilos")
    with TemporaryDirectory(prefix="todo_doble_") as ruta:
        comprobar(args.lean.resolve(), args.hilos, Path(ruta), args.banda)


if __name__ == "__main__":
    main()
