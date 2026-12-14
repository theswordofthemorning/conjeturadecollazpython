/- Las coincidencias de cimas a plazo corto se deciden con una tabla binaria. -/
import PodaMersenne

namespace PodaM
open Salidas TresUnos PruebaM

theorem franja {r c : Nat} (hc : 1≤c) (hr : r≤c) :
    2*3^(c+peso r (Z c)) ≤ 3*(2^r*iterar r (Z c)) ∧
    2^r*iterar r (Z c) < 2*3^(c+peso r (Z c)) := by
  have hp : 3^1≤3^c := Nat.pow_le_pow_right (by decide) hc
  have he := suma_uno c
  have hh : 2^(r-peso r (Z c))≤3^c :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : r-peso r (Z c)≤c))
      (Nat.pow_le_pow_left (by decide) c)
  obtain ⟨hl,hu⟩ := intervalo r (Z c)
  rw [Nat.add_comm, Nat.pow_add,Nat.mul_left_comm 2]
  constructor
  · apply Nat.le_trans _ (Nat.mul_le_mul_left 3 hl)
    rw [Nat.mul_left_comm 3]
    exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_left _ (by omega))

theorem potencia_igual {a b x : Nat} (ha : 2*3^a≤3*x ∧ x<2*3^a)
    (hb : 2*3^b≤3*x ∧ x<2*3^b) : a=b := by
  have aux (m n : Nat) (h1 : x<2*3^m) (h2 : 2*3^n≤3*x) (hl : m<n) : False := by
    have h3 : 3^(m+1)≤3^n := Nat.pow_le_pow_right (by decide) hl
    rw [Nat.pow_succ'] at h3
    omega
  rcases Nat.lt_trichotomy a b with h|h|h
  · exact False.elim (aux a b ha.2 hb.1 h)
  · exact h
  exact False.elim (aux b a hb.2 ha.1 h)

theorem cima_corta {r c d : Nat} (hc : 1≤c) (hr : r≤c) :
    Corto c (c+d) r ↔ Apto r 0 d (Z c) (Z (c+d)) := by
  rw [reloj hr (by omega)]
  refine ⟨fun he => ⟨he,?_⟩,fun h => h.1⟩
  have hl := franja hc hr
  rw [he] at hl
  have hh := potencia_igual hl (franja (by omega : 1≤c+d) (by omega : r≤c+d))
  omega

theorem tres_pasos (x : Nat) (r p q y : Nat) :
    Apto (r+3) p q (8*x+2) (8*y+2) ↔ Apto r (p+1) (q+1) (1+3*x) (1+3*y) := by
  have pasos (z : Nat) : T (T (T (8*z+2)))=1+3*z ∧
      T (T (8*z+2))%2=0 ∧ T (8*z+2)%2=1 ∧ (8*z+2)%2=0 := by
    unfold T
    split <;> split <;> split <;> omega
  obtain ⟨hx,h1,h2,h3⟩ := pasos x
  obtain ⟨hy,h4,h5,h6⟩ := pasos y
  simp only [Apto, iterar,peso,hx,hy,h1,h2,h3,h4,h5,h6]
  omega

theorem resto_cima {c : Nat} (ho : c%2=1) : Z c%8=2 := by
  have hh : 3^c%8=3 := by
    rw [show c=2*(c/2)+1 by omega,Nat.pow_succ,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod]
    simp
  have := suma_uno c
  omega

theorem corto_par {r c : Nat} (hr : r+3≤c) (ho : c%2=1) :
    Corto c (c+14) (r+3) ↔
    (Z c/8)%2^r ∈ candidatos r 1 15 1 ((3^16-1)/8) := by
  have hx := resto_cima ho
  let y := ((3^15-3)/8)+3^14*(Z c/8)
  have hy : Z (c+14)=8*y+2 := by
    have he := suma_uno (c+14)
    rw [Nat.pow_add,← suma_uno c] at he
    unfold y
    omega
  have hz : 1+3*y=(3^16-1)/8+3^15*(Z c/8) := by unfold y; omega
  rw [cima_corta (by omega) hr,← lista,hy,show Z c=8*(Z c/8)+2 by omega,
      tres_pasos,hz]
  have he : (8*(Z c/8)+2)/8=Z c/8 := by omega
  rw [he]

#print axioms cima_corta
#print axioms corto_par
end PodaM
