/- Una coincidencia en i≤s+2 se transporta hasta s+2 con j≤s+26.
   Este plazo ampliado basta para descartar todas las fechas anteriores. -/
import ClasesTercero
namespace AusenciaTercero
open Salidas RachaDerecha DosTrasRacha ArbolSalida ClasesTercero

def tempranas : List Codigo := [(28759400,38263752),(29848880,38263752),
    (18087488,38263752),(31883408,38263752)]
def primeras := clases.filter fun c => decide (c ∉ tempranas)

def alto (c : Codigo) : Nat := if c.1%32=15 then 2 else 0
def factor (c : Codigo) : Nat := if c.1%8=2 then 3 else 1

def raiz (c : Codigo) : Nodo :=
    let s := alto c
    let L := 3^s*factor c
    ⟨L*81*c.2,L*(81*c.1+21),2^s*4,2^s⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 20000000

theorem datos : primeras.length=86 ∧
    (primeras.map (fun c => periodo/c.2)).sum=4679 ∧
    (∀ c ∈ tempranas, c ∈ clases) ∧
    ∀ c ∈ primeras, (c.1%8=0 ∧ c.2%8=0) ∨ (c.1%8=2 ∧ c.2%8=0) ∨
        (c.1%32=15 ∧ c.2%32=0) := by decide +kernel

theorem vacias : ∀ c ∈ primeras, buscar c.2 c.1 0 (alto c+26) (raiz c)=[] := by
  decide +kernel

#print axioms datos
#print axioms vacias
end AusenciaTercero
