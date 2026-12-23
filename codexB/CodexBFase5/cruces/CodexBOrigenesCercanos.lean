import CodexBBandaDeCatorce

/- Codex B · Una separación pequeña entre los viajeros que salen
   por una pieza de esta red basta para absorber el error afín. -/
namespace CodexBOrigenesCercanos
open Salidas Reinicios CodexBArranque CodexBTextoDeUves CodexBCuentaCatorce
open CodexBIntermedioNecesario CodexBCincoPuertas
open CodexBNudoDeV (En cuatro)
variable {r s x y z w : ℕ} {d : Pieza} {L K : List Pieza}

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 50000 in
theorem comprueba : QuinceMenos.pendientes.all (fun r=>decide
    (r<3000 → ¬(r=91) → ¬emite r ∧ iterar 16 r%4096∉[3455,1215,2719,1983,1951]))=true :=
  by decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes
theorem minimo (p : En r x) (h : x<3000) (e : x≠91) :
    ¬emite r ∧ iterar 16 x%4096∉[3455,1215,2719,1983,1951] := by
  have g : x=r := by have := p.2;omega
  subst x
  exact (of_decide_eq_true (List.all_eq_true.mp comprueba _ p.1)) h e

theorem primero (p : enlace d x y) : x%4=3 ∧ (x=91 ∨ 3000≤x) := by
  cases d with
  | una r s =>
    rw [enlace] at p
    refine ⟨cuatro p.1,or_iff_not_imp_left.mpr fun t=>le_of_not_gt fun h=>?_⟩
    apply (minimo p.1 h t).1
    have u := CodexBRestosDeEntrada.sube p.1.1 (necesario p)
    rw [fuente,List.mem_filter,decide_eq_true_eq] at u
    exact u.2
  | dos r s =>
    rw [enlace] at p
    refine ⟨cuatro p.1,or_iff_not_imp_left.mpr fun t=>le_of_not_gt fun h=>?_⟩
    apply (minimo p.1 h t).2
    obtain ⟨j,u⟩ := p.2.2.1
    rw [u,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (cinco p.2.1.1).1,puerta]
    split_ifs <;> simp

theorem rasgo (n : L≠[]) (p : lee L x z) : x%4=3 ∧ (x=91 ∨ 3000≤x) := by
  cases L with
  | nil => contradiction
  | cons d L => rw [lee] at p;obtain ⟨_,a,_⟩ := p;exact primero a

theorem distancia (n : L≠[]) (m : K≠[]) (p : lee L x z) (q : lee K y w) (l : x<y) :
    500*(x+10)≤501*(y+1) := by
  have a := rasgo n p
  have b := rasgo m q
  omega

end CodexBOrigenesCercanos
#print axioms CodexBOrigenesCercanos.comprueba
#print axioms CodexBOrigenesCercanos.distancia
