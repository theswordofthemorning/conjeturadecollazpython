"""Escribir una tabla literal para el verificador del núcleo en CodexBEnlace."""
import argparse
from pathlib import Path


def generar(entrada, nombre):
    lineas = entrada.read_text().splitlines()
    n = int(lineas[0])
    assert n == len(lineas)-1
    tabla = [list(map(int, r.split())) for r in lineas[1:]]
    assert all(len(r) == 5 for r in tabla)
    print("import CodexBEnlace\n")
    print("/- Codex B · Tabla generada por CodexBTabla.py. -/")
    print("namespace", nombre)
    print("open Salidas CodexBEnlace")
    print("set_option maxRecDepth 32000")
    print("set_option maxHeartbeats 10000000")
    print("def datos : Tabla := #[")
    print(",\n".join("  ⟨" + ", ".join(map(str, f)) + "⟩" for f in tabla) + " ]\n")
    print("""theorem correcta : buena datos := by
  unfold buena
  decide +kernel

theorem hallazgo {x t n : Nat} (d : x+1=2^16*t)
    (e : estado datos n 2 (iterar 16 x)=1) :
    0<x-1 ∧ x-1<x ∧ iterar (16+n) (x-1)=iterar (16+n) x :=
  socio correcta d e

#print axioms correcta
#print axioms hallazgo""")
    print("end", nombre)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--entrada", type=Path, required=True)
    p.add_argument("--nombre", required=True)
    op = p.parse_args()
    if not op.nombre.isidentifier() or not op.nombre.startswith("CodexB"):
        p.error("Nombre de módulo inválido")
    generar(op.entrada, op.nombre)
