import HijoImpar

/-!
  Elevación de las partículas y colores estables desde un umbral.
  El caso M=0 consume todos los bits. Con umbral positivo bastan
  los plazos de longitud a lo sumo la mitad de la binaria.
-/
namespace Franja
open Finset Auditoria Fibras Salidas Fuse Fuse.Linear TresPistas
open CollatzLocal CollatzLocal.Narrow.TailDensity
open scoped Classical
variable {F : ℕ → Prop} {M m k x : ℕ} {p q : Pt}

theorem alto (hf : After M F) (hx : M*2^k ≤ x) :
    F (iterar k x) ↔ F x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have hu : M ≤ x := (Nat.le_mul_of_pos_right _ (by positivity : 0<2^(k+1))).trans hx
    have ht : M*2^k ≤ T x := by
      rw [pow_succ,←mul_assoc] at hx
      unfold T
      split <;> omega
    exact (ih ht).trans (hf x hu)

theorem alza (p : Pt) (x : ℕ) : x ≤ lift p x :=
  (Nat.le_mul_of_pos_left _ (by positivity : 0<(3:ℕ)^p.1)).trans (Nat.le_add_left ..)

theorem transmite (hf : After M F) (hx : M*2^k ≤ x) (he : juntas k x p q) :
    F (lift p x) ↔ F (lift q x) := by
  rw [←alto hf (hx.trans (alza p x)),←alto hf (hx.trans (alza q x)),(exacta.mp he).1]

theorem plazo_seguro (hm : M=0 ∨ 2≤m) (hx : M*M ≤ x) :
    M*2^plazo m x ≤ x := by
  rcases hm with rfl|h
  · simp
  rcases Nat.eq_zero_or_pos x with e|e
  · subst x
    have : M=0 := by nlinarith
    simp [this]
  have hs : 2*plazo m x ≤ Nat.log 2 x :=
    (Nat.mul_le_mul_right _ h).trans (Nat.mul_div_le _ _)
  have hu : (2:ℕ)^plazo m x * 2^plazo m x ≤ x := by
    rw [←pow_add,←two_mul]
    exact (Nat.pow_le_pow_right (by decide) hs).trans (Nat.pow_log_le_self 2 e.ne')
  rcases le_total M (2^plazo m x) with hl|hl
  · exact (Nat.mul_le_mul_right _ hl).trans hu
  exact (Nat.mul_le_mul_left _ hl).trans hx

theorem alzar_serie (p : Pt) {H : ℕ → Prop} (h : Summable (costeQ H)) :
    Summable (costeQ (fun x => H (lift p x))) := by
  have hi : Function.Injective (lift p) := by
    intro x y he
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<(3:ℕ)^p.1) (Nat.add_left_cancel he)
  let A := p.2 + 3^p.1
  refine Summable.of_nonneg_of_le (coste_positivo _) ?_ ((h.comp_injective hi).mul_left (A:ℝ))
  intro x
  simp only [Function.comp_apply]
  by_cases hx : H (lift p x)
  · simp only [costeQ,hx,ite_true]
    rcases Nat.eq_zero_or_pos x with e|e
    · simp [e]; positivity
    have h1 : (0:ℝ) < x := by exact_mod_cast e
    have h2 : (0:ℝ) < lift p x := by exact_mod_cast e.trans_le (alza p x)
    rw [←mul_div_assoc,div_le_div_iff₀ h1 h2,one_mul,mul_one]
    exact_mod_cast (show lift p x ≤ A*x by
      rw [lift,show A=p.2+3^p.1 from rfl,add_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ e) _)
  simp [costeQ,hx]

theorem lentas (s : Finset Pt) :
    Summable (costeQ (fun x => ¬∀ p ∈ s, Rapido (lift p x))) := by
  refine suma_subconjunto ?_ (finita s (fun p => alzar_serie p serie))
  intro x h
  push Not at h
  exact h

#print axioms alto
#print axioms alza
#print axioms transmite
#print axioms plazo_seguro
#print axioms alzar_serie
#print axioms lentas
end Franja
