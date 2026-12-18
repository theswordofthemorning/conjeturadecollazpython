"""Certificar las progresiones de la tabla en la lista de QuinceMenos."""
from argparse import ArgumentParser
from pathlib import Path
import csv


def generar(tabla,orden,destino,bloque):
    padres = list(map(int,orden.read_text().split()))
    with tabla.open() as f:
        filas = {int(r["padre"]):(int(r["b"]),int(r["m"])) for r in csv.DictReader(f)}
    assert len(padres)==len(filas)==6800 and set(filas)==set(padres)
    assert 1<=bloque<=250
    cabecera = """import Tardio27
namespace Filas27
open Tardio27
set_option maxHeartbeats 140000000
set_option maxRecDepth 40000
"""
    cuerpo = []
    lista = []
    for i in range(0,len(padres),bloque):
        datos = ",\n  ".join(f"⟨{a},{filas[a][0]},{filas[a][1]}⟩" for a in padres[i:i+bloque])
        cuerpo.append(f"""def p{i} : List Fila := [
  {datos}]
theorem ok{i} : p{i}.all bien=true := by decide +kernel
""")
        lista.append(i)
    nombres = " ++ ".join(f"p{i}" for i in lista)
    validados = ", ".join(f"ok{i}" for i in lista)
    fin = f"""
def lista : List Fila := {nombres}
theorem aprobadas : lista.all bien=true := by
  unfold lista
  simp only [List.all_append, Bool.true_and, {validados}]

theorem completas : lista.map Fila.padre=QuinceMenos.pendientes := by decide +kernel

theorem universal {{r : Nat}} (hr : r ∈ QuinceMenos.pendientes) :
    ∃ f ∈ lista, f.padre=r ∧ bien f=true ∧
      ∀ s, ∃ k, k<2^(s+2) ∧ ∀ v, Familia f s (k+2^(s+2)*v) := by
  rw [← completas,List.mem_map] at hr
  obtain ⟨f,h,g⟩ := hr
  have a := List.all_eq_true.mp aprobadas f h
  exact ⟨f,h,g,a,fechas a⟩

end Filas27
#print axioms Filas27.aprobadas
#print axioms Filas27.completas
#print axioms Filas27.universal
"""
    destino.write_text(cabecera+"\n".join(cuerpo)+fin)


if __name__=="__main__":
    p = ArgumentParser(description=__doc__)
    for nombre in ("tabla","orden","destino"):
        p.add_argument("--"+nombre,required=True,type=Path)
    p.add_argument("--bloque",required=True,type=int)
    generar(**vars(p.parse_args()))
