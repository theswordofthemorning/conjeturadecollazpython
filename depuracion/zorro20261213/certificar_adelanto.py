"""Atestiguar en Lean la reunión previa al descenso para cada padre que la tiene."""
from argparse import ArgumentParser
from pathlib import Path
import json

INICIO = """import AntesDeBajar
namespace RamaImpar.Anticipadas
open Salidas Reinicios
set_option maxHeartbeats 14000000
set_option maxRecDepth 14000

structure Fila where
  r : Nat
  n : Nat
  m : Nat
  H : Nat
  j : Nat

def vale (f : Fila) : Bool :=
  decide (f.n%589824=f.r ∧ 0<f.m ∧ f.m<f.n ∧ f.H≤52 ∧
    iterar f.j f.m=iterar f.H f.n ∧ peso f.j f.m≤peso f.H f.n+2 ∧
    2^f.j*3^(peso f.H f.n+2-peso f.j f.m)≤9*2^f.H ∧
    Vigentes.mide f.H f.n 1 1 32 (32*3^f.H)=true)

theorem sirve {f : Fila} (e : vale f=true) :
    f.n%589824=f.r ∧ f.H≤52 ∧ Adelanto f.n f.H := by
  obtain ⟨r,p,b,h,v,w,c,t⟩ := of_decide_eq_true e
  exact ⟨r,h,adelanto (by omega) t (daDirecta ⟨f.m,f.j,p,b,v,w,c⟩)⟩

"""
FINAL = """
theorem todas (f : Fila) (h : f∈filas) :
    f.n%589824=f.r ∧ f.H≤52 ∧ Adelanto f.n f.H :=
  sirve (List.all_eq_true.mp prueba f h)

#print axioms prueba
#print axioms todas
end RamaImpar.Anticipadas
"""


def generar(ruta,destino):
    visitas = {r:fin[2] for r,_,_,_,_,_,fin,_ in
               map(json.loads,(ruta/'radios_minimos_20261215.jsonl').read_text().splitlines())}
    filas = []
    padres = set()
    for r,cuenta,ejemplo in map(json.loads,(ruta/'descenso_radios_20261215.jsonl').read_text().splitlines()):
        assert bool(cuenta[1])==bool(ejemplo)
        if ejemplo:
            _,n,m,l,_ = ejemplo
            filas.append(f'  ⟨{r},{n},{m},{16+l},{visitas[r]+l}⟩')
            padres.add(r)
    assert len(filas)==len(padres)==972
    bloques = []
    with destino.open('w') as f:
        f.write(INICIO)
        for i in range(0,len(filas),36):
            nombre = f'lote{i}'
            bloques.append(nombre)
            f.write(f'def {nombre} : List Fila := [\n'+',\n'.join(filas[i:i+36])+']\n')
            f.write(f'theorem {nombre}Ok : {nombre}.all vale=true := by decide +kernel\n\n')
        f.write('def filas := '+' ++ '.join(bloques)+'\n')
        f.write('theorem prueba : filas.all vale=true := by\n')
        f.write('  simp only [filas,List.all_append,Bool.true_and,'+', '.join(b+'Ok' for b in bloques)+']\n')
        f.write(FINAL)


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta',type=Path,required=True)
    parser.add_argument('--destino',type=Path,required=True)
    args = parser.parse_args()
    generar(args.ruta,args.destino)
