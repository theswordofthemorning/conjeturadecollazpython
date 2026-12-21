"""Tabla Lean de los 941 primeros descensos largos del panel de 21 bits."""
from argparse import ArgumentParser
from csv import DictReader
from pathlib import Path


def escribir(archivo):
    with archivo.open(encoding="utf-8") as origen:
        datos = [(int(f["padre"]),int(f["t"]),int(f["primer_descenso"])) for f in DictReader(origen)]
    assert len(datos)==941 and datos==sorted(set(datos))
    assert len(set((r,t) for r,t,j in datos))==941
    print("""import PlazoPiloto
import ColaCeros

/- Tabla de F4-70 producida por control/tablaPadres.py. La lista es
   externa. Lean comprueba en cada uno de los orígenes la primera caída. -/
namespace DescensosPadres
open Salidas Cota
set_option maxRecDepth 12000
set_option maxHeartbeats 0

def datos : List (Nat × Nat × Nat) :=
  [""",end="")
    for i,(r,t,j) in enumerate(datos):
        if i:
            print(",\n   " if i%4==0 else ", ",end="")
        print(f"({r},{t},{j})",end="")
    print("""]

def prueba (p : Nat × Nat × Nat) : Bool :=
  let x := inicio p.1 p.2.1
  let j := p.2.2
  decide (389 < j ∧ j ≤ 550 ∧ (548 < j → x = 898696369947)) &&
    DescensosPiloto.primer x j x

theorem calculo : datos.all prueba = true := by decide +kernel

theorem primeros {r t j : Nat} (h : (r,t,j) ∈ datos) :
    389 < j ∧ j ≤ 550 ∧ (548 < j → inicio r t = 898696369947) ∧
      iterar j (inicio r t) < inicio r t ∧ ∀ i<j, inicio r t ≤ iterar i (inicio r t) := by
  have e := List.all_eq_true.mp calculo _ h
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨lo,hi,m⟩ := of_decide_eq_true a
  exact ⟨lo,hi,m,DescensosPiloto.significado b⟩

end DescensosPadres
#print axioms DescensosPadres.primeros""")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--tabla", type=Path, required=True)
    escribir(parser.parse_args().tabla)
