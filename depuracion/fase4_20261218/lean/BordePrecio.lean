import RelojPrecio

/- Sólo se supone el agotamiento ya censado. Se prueba el borde en el núcleo. -/
namespace BordePrecio
open Reinicios Salidas PrecioNatural UltimaAltura CimaCiclo RelojPrecio
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def pierde (r : Nat) : Bool :=
  (List.range 49).any (fun i => decide (3^peso i (2788009001+r)<2^i))

theorem borde : (List.range 448).all pierde=true := by decide +kernel

theorem extiende (g : agotada 448 2788009000) : agotada 448 2788009448 := by
  intro y p l h
  by_cases e : y≤2788009000
  · exact g y p e h
  have a:=List.all_eq_true.mp borde (y-2788009001) (List.mem_range.mpr (by omega))
  obtain ⟨i,v,f⟩:=List.any_eq_true.mp a
  rw [show 2788009001+(y-2788009001)=y by omega] at f
  have :=List.mem_range.mp v
  exact Nat.not_lt_of_ge (h i (by omega)) (of_decide_eq_true f)

theorem intervalo (g : agotada 448 2788009000) {x : Nat} (h : 214322≤x)
    (l : x≤2788009000) (j : Nat) :
    (¬visita x j ↔ ¬mejora x j) ∧ (¬visita x j → j<448) :=
  coinciden h (by omega : x+448≤2788009448) (extiende g) j

#print axioms borde
#print axioms intervalo
end BordePrecio
