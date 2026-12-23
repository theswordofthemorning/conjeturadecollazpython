import CodexBDosPares

/- Codex B · Por qué el visitante con cuatro impares y dos pares
   más sigue siendo menor al quitar un prefijo del visitante. -/
namespace CodexBVisitanteBase
open Salidas Reinicios CodexBPrecioDeTres CodexBCuatroImpares CodexBDosPares
variable {x y d j n i : ℕ}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem corta : QuinceMenos.pendientes.all (fun r=>if r<121 then
    decide (2^22*iterar 16 r<3^(peso 16 r+4)*r) else true)=true := by decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes

theorem margen (a : x%589824∈QuinceMenos.pendientes) :
    2^22*iterar 16 x<3^(peso 16 x+4)*x := by
  by_cases h : x<121
  · rw [Nat.mod_eq_of_lt (by omega : x<589824)] at a
    have v := List.all_eq_true.mp corta x a
    rw [ite_eq_left h] at v
    exact of_decide_eq_true v
  have t := peso_padre a
  have b : 2^(16-peso 16 x)≤32 :=
    Nat.pow_le_pow_right (by decide) (by omega : 16-peso 16 x≤5)
  calc
    _ ≤ 64*(2^16*(iterar 16 x+1)) := by
      rw [show (2:ℕ)^22=64*2^16 by decide,←mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ ≤ 64*(3^peso 16 x*(x+2^(16-peso 16 x))) := Nat.mul_le_mul_left _ (RelojPar.altos _ _)
    _ = 3^peso 16 x*(64*(x+2^(16-peso 16 x))) := by ring
    _ < 3^peso 16 x*(81*x) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = _ := by rw [pow_add,←mul_assoc];rfl

def Cuatro (x y j : ℕ) :=
  iterar (j+6) y=iterar j x ∧ peso (j+6) y=peso j x+4

theorem avanza (g : Cuatro x y j) (u : j≤d) : Cuatro x y d := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le u
  unfold Cuatro
  rw [show j+s+6=j+6+s by omega,sumar (j+6),sumar j s x,
    Cota.sumaPeso (j+6),Cota.sumaPeso j s x,g.1,g.2]
  exact ⟨rfl,by omega⟩

theorem menor (a : x%589824∈QuinceMenos.pendientes) (u : j≤16) (g : Cuatro x y j) :
    0<y ∧ y<x := by
  have v := avanza g u
  have l := BasesPadres.cota 22 y
  change iterar 22 y=iterar 16 x ∧ peso 22 y=peso 16 x+4 at v
  rw [v.1,v.2] at l
  refine ⟨?_,lt_of_mul_lt_mul_left (l.trans_lt (margen a)) (Nat.zero_le _)⟩
  by_contra! p
  have b (n : ℕ) : peso n 0=0 := by
    induction n with
    | zero => rw [peso]
    | succ n ih => rw [peso,show T 0=0 by rw [T];rfl,ih]
  have c := v.2
  rw [Nat.eq_zero_of_le_zero p,b] at c
  omega

theorem dos_impares (a : x%589824∈QuinceMenos.pendientes)
    (u : j≤16) (g : Cuatro x y j) : 4∣y+1 :=
  (RamaImpar.racha 2 y).mp ((traslado (n:=2) a u g.1 (by rw [g.2])).2 (by omega))

end CodexBVisitanteBase
#print axioms CodexBVisitanteBase.corta
#print axioms CodexBVisitanteBase.margen
#print axioms CodexBVisitanteBase.avanza
#print axioms CodexBVisitanteBase.menor
#print axioms CodexBVisitanteBase.dos_impares
