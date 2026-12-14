/- Reducción a cuatro niveles del peso de Rozier. No supone abc. -/
import FrecuenciaRama

namespace CuatroNiveles
open Salidas Copa TresUnos

theorem primera {j x q : Nat} (h : q ≤ peso j x) :
    ∃ r, q ≤ r ∧ r ≤ j ∧ peso r x = q := by
  induction j with
  | zero =>
    have := PruebaM.peso_le 0 x
    exact ⟨0, by omega, by omega, by omega⟩
  | succ j ih =>
    by_cases ha : q ≤ peso j x
    · obtain ⟨r, hr, hs, he⟩ := ih ha
      exact ⟨r, hr, by omega, he⟩
    have ht := InicioTernario.peso_suma j 1 x
    have := PruebaM.peso_le 1 (iterar j x)
    have := PruebaM.peso_le (j+1) x
    exact ⟨j+1, by omega, by omega, by omega⟩

theorem anteponer (a r x : Nat) :
    peso (a+r) (2^a*x) = peso r x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, Nat.pow_succ', Nat.mul_assoc, peso,
      Salidas.paso (2^a*x) (Or.inl rfl), ih, Nat.mul_mod_right, Nat.add_zero]

def Nivel (u v k A : Nat) : Prop :=
  ∀ y, 0 < y → peso (u*k) y = 228*k → A * 2^((u-v)*k) < y

def Cuatro (k A : Nat) : Prop :=
  Nivel 366 351 k A ∧ Nivel 351 329 k A ∧ Nivel 329 294 k A ∧ Nivel 294 228 k A

theorem descartar {u v k A x r : Nat} (h : Nivel u v k A) (hx : 0 < x) (ha : x ≤ A)
    (hr : peso r x = 228*k) (hi : v*k ≤ r) (hs : r ≤ u*k) : False := by
  let a := u*k-r
  have he : a+r = u*k := Nat.sub_add_cancel hs
  have hl : a ≤ (u-v)*k := by rw [Nat.sub_mul]; unfold a; omega
  have hu := anteponer a r x
  rw [he, hr] at hu
  have hp := h _ (Nat.mul_pos (Nat.pow_pos (by decide)) hx) hu
  rw [Nat.mul_comm (2^a)] at hp
  exact Nat.not_lt_of_le (Nat.mul_le_mul ha (Nat.pow_le_pow_right (by decide) hl)) hp

theorem menos {k A x : Nat} (h : Cuatro k A) (hx : 0 < x) (ha : x ≤ A) :
    peso (366*k) x < 228*k := by
  apply Nat.lt_of_not_ge
  intro he
  obtain ⟨r, hi, hs, hr⟩ := primera he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  by_cases ha₁ : 351*k ≤ r
  · exact descartar h₁ hx ha hr ha₁ hs
  by_cases ha₂ : 329*k ≤ r
  · exact descartar h₂ hx ha hr ha₂ (by omega)
  by_cases ha₃ : 294*k ≤ r
  · exact descartar h₃ hx ha hr ha₃ (by omega)
  exact descartar h₄ hx ha hr hi (by omega)

theorem suficiente (h : ∀ A K, ∃ k, K ≤ k ∧ Cuatro k A) {x : Nat} (hx : 0 < x) :
    Llega x := by
  obtain ⟨k, hk, hc⟩ := h x (x.log2+1)
  have := menos hc hx (Nat.le_refl _)
  apply Classical.byContradiction
  intro hn
  have := FrecuenciaRama.alto hx hn (366*k)
  omega

/-- LBH con exponente C natural, sólo en j = u*k, q = 228*k. -/
def Cota (u k C : Nat) : Prop :=
  ∀ y, 0 < y → peso (u*k) y = 228*k →
    (2^u * 228^228 * (u-228)^(u-228))^k ≤ y * (u*k)^C * (u^u)^k

def Margen (u v : Nat) : Prop :=
  2^(u-v+1) * u^u ≤ 2^u * 228^228 * (u-228)^(u-228)

theorem margenes : Margen 366 351 ∧ Margen 351 329 ∧ Margen 329 294 ∧ Margen 294 228 := by
  unfold Margen
  decide +kernel

theorem cuadrado (m : Nat) (hm : 4 ≤ m) : m*m ≤ 2^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : 4 ≤ m
    · have hh := Nat.mul_le_mul_right m h
      rw [Nat.succ_mul, Nat.mul_succ, Nat.pow_succ]
      have := ih h
      omega
    have : m = 3 := by omega
    subst m
    decide

theorem exponente (A C K : Nat) :
    ∃ k, K ≤ k ∧ A*(366*k)^C < 2^k := by
  let m := K+A+9+2*C
  have hk : m < 2^m := Nat.lt_two_pow_self
  have h9 : 9 ≤ m := by unfold m; omega
  refine ⟨2^m, by unfold m at *; omega, ?_⟩
  have ha : A ≤ 2^A := Nat.le_of_lt Nat.lt_two_pow_self
  have hu := Nat.mul_le_mul_right (2^m) (by decide : 366 ≤ 2^9)
  have he := Nat.mul_le_mul ha (Nat.pow_le_pow_left hu C)
  rw [← Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_add] at he
  apply Nat.lt_of_le_of_lt he
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr
  have hb := Nat.mul_le_mul_right C (show 9+m ≤ m*2 by omega)
  rw [Nat.mul_assoc] at hb
  have hd := Nat.mul_le_mul_left m (show 2*C+1 ≤ m by unfold m; omega)
  rw [Nat.mul_add, Nat.mul_one] at hd
  have hm : A < m := by unfold m; omega
  have := cuadrado m (by omega)
  omega

theorem aplicar {u v k A C : Nat} (hu : 0 < u) (hs : u ≤ 366) (hm : Margen u v)
    (he : A*(366*k)^C < 2^k) (hc : Cota u k C) : Nivel u v k A := by
  intro y hy hp
  have ht := Nat.le_trans (Nat.pow_le_pow_left hm k) (hc y hy hp)
  rw [Nat.mul_pow (2^(u-v+1)), ← Nat.pow_mul, Nat.add_mul, Nat.one_mul, Nat.pow_add] at ht
  have hb := Nat.le_of_mul_le_mul_right ht (Nat.pow_pos (Nat.pow_pos hu))
  have hl := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.mul_le_mul_right k hs) C)) he
  have hl' := Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left hl (Nat.pow_pos (by decide))) hb
  rw [← Nat.mul_assoc, Nat.mul_comm _ A] at hl'
  exact Nat.lt_of_mul_lt_mul_right hl'

def Restriccion (C k : Nat) : Prop :=
  Cota 366 k C ∧ Cota 351 k C ∧ Cota 329 k C ∧ Cota 294 k C

theorem desde_lbh {C : Nat} (h : ∀ k, 0 < k → Restriccion C k)
    {x : Nat} (hx : 0 < x) : Llega x := by
  refine suficiente ?_ hx
  intro A K
  obtain ⟨k,hk,he⟩ := exponente A C (K+1)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h k (by omega)
  obtain ⟨m₁,m₂,m₃,m₄⟩ := margenes
  exact ⟨k, by omega, aplicar (by decide) (by decide) m₁ he h₁,
    aplicar (by decide) (by decide) m₂ he h₂,
    aplicar (by decide) (by decide) m₃ he h₃,
    aplicar (by decide) (by decide) m₄ he h₄⟩

#print axioms desde_lbh
#print axioms menos
#print axioms suficiente
#print axioms margenes
end CuatroNiveles
