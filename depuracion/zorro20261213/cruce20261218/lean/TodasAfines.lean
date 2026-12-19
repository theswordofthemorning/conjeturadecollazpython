import PasoMovil

/-!
  La pérdida armónica se suma sobre todas las escalas y sobre todas
  las formas con 0<a, a+b≤2^h. Los coeficientes pueden depender de u.
-/
namespace Escalas
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power RelojesLibres Auditoria Ritmo
open scoped Classical
noncomputable section
variable {a b c d u x y h k H i j : ℕ} {S : Finset ℕ}

def admite (h u : ℕ) := 0<h ∧ 0<u ∧ rango u < 2^h
def coef (h a b : ℕ) := 0<a ∧ a+b ≤ 2^h
def cumple (u : ℕ) := ∀ h, admite h u → ∀ a b, coef h a b → exito h (a*u+b)
def defecto (h u : ℕ) := admite h u ∧ ∃ a b, coef h a b ∧ ¬exito h (a*u+b)

theorem alto (ha : admite h u) (hc : coef h a b) :
    0<a*u+b ∧ a*u+b ≤ 2^h*u ∧ a*u+b < 2^(rango u+1+h) ∧ a*u+b < 2^tope h := by
  obtain ⟨hh,hu,hr⟩ := ha
  obtain ⟨hp,hc⟩ := hc
  have h1 : a*u+b ≤ 2^h*u := by
    refine le_trans ?_ (Nat.mul_le_mul_right u hc)
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hu) _
  have h2 : a*u+b < 2^(rango u+1+h) := by
    rw [pow_add,mul_comm _ (2^h)]
    exact h1.trans_lt (Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self
      (by decide : 1<2) u) (by positivity))
  have h3 : rango u+1+h ≤ tope h := by
    have := Nat.lt_two_pow_self (n:=h)
    rw [tope,pow_succ]; omega
  exact ⟨by positivity,h1,h2,h2.trans_le (Nat.pow_le_pow_right (by decide) h3)⟩

theorem una_afin (hh : 0<h) (a b : ℕ)
    (hs : ∀ u ∈ S, admite h u ∧ coef h a b ∧ ¬exito h (a*u+b)) :
    harm S ≤ (2:ℝ)^h*(fija*(1/16)^h) := by
  let U := S.image (fun u => a*u+b)
  have hc : harm U ≤ fija*(1/16)^h := by
    refine censura hh ?_
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨hu,hp,he⟩ := hs u hu
    exact ⟨(alto hu hp).2.2.2,he⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity))
  have hi : Set.InjOn (fun u => a*u+b) S := by
    intro x hx y _ e
    exact Nat.eq_of_mul_eq_mul_left (hs x hx).2.1.1 (Nat.add_right_cancel e)
  unfold U
  rw [harm,harm,sum_image hi,mul_sum]
  refine sum_le_sum fun u hu => ?_
  obtain ⟨hu,hp,_⟩ := hs u hu
  obtain ⟨h1,h2,_⟩ := alto hu hp
  have ht := hu.2.1
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_one]
  exact_mod_cast h2

theorem por_escala (hs : ∀ u ∈ S, defecto h u) : harm S ≤ 4*fija*(1/2)^h := by
  have hc := fija_pos
  rcases S.eq_empty_or_nonempty with he|he
  · rw [he,harm,sum_empty]; positivity
  obtain ⟨u,hu⟩ := he
  have hh := (hs _ hu).1.1
  choose! A B hAB using (show ∀ u ∈ S, ∃ a b,
    coef h a b ∧ ¬exito h (a*u+b) from fun u hu => (hs u hu).2)
  let R := range (2^h+1)
  have hm (u : ℕ) (hu : u ∈ S) : A u ∈ R ∧ B u ∈ R := by
    have := (hAB u hu).1.2
    exact ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  have hl : harm S ≤ R.card*(R.card*((2:ℝ)^h*(fija*(1/16)^h))) := by
    refine harm_total A (fun u hu => (hm _ hu).1) ?_
    intro a _
    refine harm_total B (fun u hu => (hm _ (mem_filter.mp hu).1).2) ?_
    intro b _
    refine una_afin hh a b ?_
    intro u hz
    obtain ⟨h1,hb⟩ := mem_filter.mp hz
    obtain ⟨h2,ha⟩ := mem_filter.mp h1
    rw [←ha,←hb]
    exact ⟨(hs _ h2).1,hAB _ h2⟩
  have he : (R.card:ℝ) ≤ 2*2^h := by
    rw [card_range,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=h)]
  refine hl.trans ?_
  calc
    _ ≤ 2*2^h*(2*2^h*((2:ℝ)^h*(fija*(1/16)^h))) := by gcongr
    _ = _ := by
      rw [show (1:ℝ)/2=2^3*(1/16) by norm_num,mul_pow,pow_right_comm 2 3]
      ring

theorem union_armonica {P : ℕ → ℕ → Prop} {C : ℕ → ℝ}
    (hc : Summable C) (hp : ∀ i, 0≤C i)
    (h : ∀ i (S : Finset ℕ), (∀ u ∈ S, P i u) → harm S ≤ C i) :
    Summable (costeQ (fun u => ∃ i, P i u)) := by
  apply summable_of_sum_range_le (c := ∑' i, C i) (coste_positivo _)
  intro n
  let U := (range n).filter (fun u => ∃ i, P i u)
  have hu : ∀ u ∈ U, ∃ i, P i u := fun _ hu => (mem_filter.mp hu).2
  choose! indice hi using hu
  have hv (i : ℕ) (e : i ∈ U.image indice) :
      harm (U.filter (fun u => indice u=i)) ≤ C i := by
    apply h
    intro u hh
    obtain ⟨hu,rfl⟩ := mem_filter.mp hh
    exact hi u hu
  rw [show (∑ u ∈ range n, costeQ (fun u => ∃ i, P i u) u)=harm U by
    simp only [costeQ,←sum_filter,harm,U],
    harm_groups indice (fun u hu => mem_image_of_mem indice hu)]
  exact (sum_le_sum hv).trans (hc.sum_le_tsum _ fun _ _ => hp _)

theorem cubiertas : Summable (costeQ (fun u => ¬cumple u)) := by
  have hc := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num)).mul_left (4*fija)
  refine suma_subconjunto ?_ (union_armonica (P:=defecto) hc
    (fun _ => by have := fija_pos; positivity) (fun _ _ h => por_escala h))
  intro u h
  unfold cumple at h
  push Not at h
  obtain ⟨h,hu,a,b,hp,hb⟩ := h
  exact ⟨h,hu,a,b,hp,hb⟩

end
#print axioms alto
#print axioms una_afin
#print axioms por_escala
#print axioms union_armonica
#print axioms cubiertas
end Escalas
