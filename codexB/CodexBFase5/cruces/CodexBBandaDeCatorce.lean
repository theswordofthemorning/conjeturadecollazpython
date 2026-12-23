import CodexBNoventaYOcho

/- Codex B · Cota del error afín en cualquier lista de piezas de
   14 o de 28, incluidos todos los emisores cortos de R48. -/
namespace CodexBBandaDeCatorce
open Salidas Reinicios CodexBArranque CodexBTextoDeUves CodexBFilasDeLectura
open CodexBDosExcepciones CodexBDesfaseDiez CodexBUltimoBrazo CodexBIntermedioNecesario
open CodexBRestosDeEntrada CodexBCuentaCatorce CodexBCorteCatorce
open CodexBNudoDeV (En origen)
variable {r s x y w : ℕ} {d : Pieza} {L : List Pieza}

def controla (r : ℕ) :=
  16384*(iterar 14 r+29)<3^peso 14 r*(r+10) ∧ tritos r≤11
instance (r : ℕ) : Decidable (controla r) := by unfold controla;infer_instance

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 58000 in
theorem verificada : fuente.all (fun r=>decide (controla r))=true := by decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes fuente
theorem datos (h : Cita r s 14 x y) : controla r :=
  of_decide_eq_true (List.all_eq_true.mp verificada _ (sube h.1.1 (necesario h)))

theorem superior (h : Cita r s 14 x y) :
    16384*(iterar 14 x+29)<3^peso 14 r*(x+10) := by
  have k := Nat.add_lt_add_right (datos h).1 (3^peso 14 r*(589824*(x/589824)))
  rw [origen h.1,P]
  generalize x/589824=t at k ⊢
  rw [show 589824*t=2^14*(36*t) by ring,(alzar _ _ _).1]
  convert k using 1 <;> ring

theorem breve (h : Cita r s 14 x y) : Banda 14 (tritos r) x y 10 := by
  have v := necesario h
  have t := superior h
  have e : peso 14 r=tritos r+1 := by rw [tritos];have := v.1;omega
  rw [h.2.2,V,e,pow_succ',mul_assoc 3] at t
  exact ⟨uno h.2.2 (reloj v h.1),by omega⟩

theorem pieza (h : enlace d x y) : Banda (14*CodexBTextoDeUves.paso d) (precio d) x y 10 := by
  cases d with
  | una _ _ => exact breve h
  | dos r s =>
    obtain ⟨a,b⟩ := (CodexBBandaCorta.por_puerta h).2
    exact ⟨a,b.trans_le (Nat.mul_le_mul_left _ (by rw [techo];split <;> omega))⟩

theorem precioMax (h : enlace d x y) :
    (CodexBTextoDeUves.paso d=1 ∧ precio d≤11) ∨
    (CodexBTextoDeUves.paso d=2 ∧ precio d≤23) := by
  cases d with
  | una _ _ => exact Or.inl ⟨rfl,(datos h).2⟩
  | dos r _ =>
    right;refine ⟨rfl,?_⟩
    rw [precio,CodexBNudoCorto.h]
    have := CodexBTrazo.cota 16 r;omega

theorem lista (l : L≠[]) (h : lee L x y) : Banda (14*CodexBTextoDeUves.largo L) (total L) x y 10 := by
  induction L generalizing x with
  | nil => contradiction
  | cons d L ih =>
    by_cases b : L=[]
    · subst L
      rw [CodexBTextoDeUves.largo,CodexBTextoDeUves.largo,total,total,add_zero,add_zero]
      exact pieza ((simple _ _ _).mp h)
    rw [lee] at h
    obtain ⟨z,u,v⟩ := h
    rw [CodexBTextoDeUves.largo,total,mul_add]
    exact CodexBBandaCorta.une (pieza u) (ih b v) le_rfl

end CodexBBandaDeCatorce
#print axioms CodexBBandaDeCatorce.verificada
#print axioms CodexBBandaDeCatorce.breve
#print axioms CodexBBandaDeCatorce.precioMax
#print axioms CodexBBandaDeCatorce.lista
