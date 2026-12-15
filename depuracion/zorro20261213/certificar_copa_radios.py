"""Convertir los testigos físicos del corte 52 en reducciones afines de Lean."""
from argparse import ArgumentParser
from pathlib import Path
import json

CABECERA = """import VisitanteDesplazado
namespace RamaImpar.Radios
open Salidas Reinicios
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

structure Fila where
  r : Nat
  n : Nat
  m : Nat
  j : Nat
  y : Nat

def valida (f : Fila) : Bool :=
  decide (f.n%589824=f.r ∧ 0<f.m ∧ f.m<f.n ∧ iterar 52 f.n=f.y ∧
    iterar f.j f.m=f.y ∧ peso f.j f.m≤peso 52 f.n+2 ∧
    2^f.j*3^(peso 52 f.n+2-peso f.j f.m)≤9*2^52)

theorem sirve {f : Fila} (v : valida f=true) :
    f.n%589824=f.r ∧ Directa f.n 52 := by
  obtain ⟨r,p,b,e,u,w,c⟩ := of_decide_eq_true v
  exact ⟨r,daDirecta ⟨f.m,f.j,p,b,u.trans e.symm,w,c⟩⟩

"""
CIERRE = """
theorem todas (f : Fila) (h : f∈filas) : f.n%589824=f.r ∧ Directa f.n 52 :=
  sirve (List.all_eq_true.mp comprobacion f h)

#print axioms comprobacion
#print axioms todas
end RamaImpar.Radios
"""


def generar(ruta,destino):
    visitas = {r:fin[2] for r,_,_,_,_,_,fin,_ in
               map(json.loads,(ruta/'radios_minimos_20261215.jsonl').read_text().splitlines())}
    tabla = []
    padres = set()
    for r,_,(_,n,m,y) in map(json.loads,(ruta/'copa_radios_20261215.jsonl').read_text().splitlines()):
        tabla.append(f'  ⟨{r},{n},{m},{visitas[r]+36},{y}⟩')
        padres.add(r)
    assert len(tabla)==len(padres)==len(visitas)==1918
    bloques = []
    with destino.open('w') as f:
        f.write(CABECERA)
        for i in range(0,len(tabla),48):
            nombre = f'lote{i}'
            bloques.append(nombre)
            f.write(f'def {nombre} : List Fila := [\n'+',\n'.join(tabla[i:i+48])+']\n')
            f.write(f'theorem {nombre}Ok : {nombre}.all valida=true := by decide +kernel\n\n')
        f.write('def filas := '+' ++ '.join(bloques)+'\n')
        f.write('theorem comprobacion : filas.all valida=true := by\n')
        f.write('  simp only [filas,List.all_append,Bool.true_and,'+', '.join(b+'Ok' for b in bloques)+']\n')
        f.write(CIERRE)


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta',type=Path,required=True)
    parser.add_argument('--destino',type=Path,required=True)
    opciones = parser.parse_args()
    generar(opciones.ruta,opciones.destino)
