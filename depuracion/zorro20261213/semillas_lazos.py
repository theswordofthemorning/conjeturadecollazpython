"""Certificado racional de masa para el árbol impar y seis rutas entre las dos filas."""
from argparse import ArgumentParser
from math import isqrt
from pathlib import Path

from caminos_una_clase import seguir


def pesos():
    factores = [isqrt(isqrt(27*10**24//8**k)) for k in range(1, 19)]
    tabla = [10000 if i % 3 else 0 for i in range(243)]
    for _ in range(15):
        nueva = []
        for x in range(243):
            opciones = []
            for y in (x, x+243, x+486):
                total = sum(tabla[(y << k)//3 % 243]*f
                            for k, f in enumerate(factores, 1) if (y << k) % 9 in (4, 7))
                opciones.append(total//10**6)
            nueva.append(min(opciones))
        tabla = [100000*t//max(nueva) for t in nueva]
    return tabla, factores


def emitir(destino):
    tabla, factores = pesos()
    codigo = ["""import ReunionLazo
namespace SemillasLazo
open Ramas
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096""",
              f"def pesos : Array Nat := #{tabla}",
              f"def factores : List Nat := {factores}",
              """
def terminos (x k : Nat) (fs : List Nat) : Nat :=
  match fs with
  | [] => 0
  | c::cs =>
    let y := 2^k*x
    (if y%9=4 ∨ y%9=7 then c*pesos[(y/3)%243]! else 0) + terminos x (k+1) cs

def balance (x : Nat) : Bool :=
  (x%3 == 0) || (0 < pesos[x%243]! && 1000000*pesos[x%243]! ≤ terminos x 1 factores)

theorem redondeo :
    factores.length=18 ∧ pesos.size=243 ∧
    (List.range 18).all (fun i => factores[i]!^4 * 8^(i+1) ≤ 27*10^24)=true := by
  decide +kernel
"""]
    for a in range(0, 729, 81):
        codigo.append(f"""theorem tanda{a} :
    (List.range 81).all (fun i => balance ({a}+i))=true := by decide +kernel""")
    codigo.append("""
def filtro (a b : Nat) (p : Afin) :=
  BandaLazo.Test p && 3*a ≤ p.1 && 3*b ≤ p.2 && p.1 ≤ 1157*a && p.2 ≤ 1157*b
""")
    lineas = Path(__file__).with_name('puente_lazos_20261217.txt').read_text().splitlines()
    for fila in lineas:
        pendiente, termino, ruta = fila.split()
        a, b = int(pendiente), int(termino)
        puntos = [(a, b)]
        for i in ruta:
            puntos.append(seguir(24, 19, puntos[-1], int(i)))
        assert puntos[-1] == (2*a, 2*b)
        codigo.append(f"""theorem camino{a}_{b} :
    valido (filtro {a} {b}) ({a},{b}) ({2*a},{2*b}) {puntos[1:-1]}=true := by decide +kernel""")
    codigo.extend(["#print axioms redondeo", "#print axioms tanda0", "#print axioms tanda648",
                   "#print axioms camino48_23", "#print axioms camino96_83", "end SemillasLazo"])
    destino.write_text("\n".join(codigo)+"\n")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--destino", type=Path, required=True)
    emitir(parser.parse_args().destino)
