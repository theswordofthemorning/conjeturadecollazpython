/- El factor común g se cancela sin pérdida, incluso si contiene
   potencias de 2 o de 3. -/
import ReducirUnion
namespace Camaleonas.Uniones
open OAI.NumberTheory.ABC Real
variable {a b c i j u v : ℕ} {ε M : ℝ}

def Cota (ε M : ℝ) := ∀ x y z : ℕ, 0<x → 0<y → 0<z → x+y=z → x.Coprime y →
  (z:ℝ)≤M*(radical (x*y*z):ℝ)^(1+ε)

theorem orientar (hp : Cota ε M) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hs : Suma a b c) (hg : a.Coprime b) :
    (b:ℝ)≤M*(radical (a*b*c):ℝ)^(1+ε) := by
  rcases hs with h|h|h
  · exact (Nat.cast_le.mpr (show b≤c by omega)).trans (hp _ _ _ ha hb hc h hg)
  · have he : a.Coprime c := by
      rw [←h,Nat.coprime_self_add_right] at hg; exact hg
    rw [mul_right_comm a]
    exact hp _ _ _ ha hc hb h he
  · have he : b.Coprime c := by
      rw [←h] at hg
      have ht := hg.symm
      rwa [Nat.coprime_self_add_right] at ht
    rw [show a*b*c=b*c*a by ring]
    exact (Nat.cast_le.mpr (show b≤a by omega)).trans (hp _ _ _ hb hc ha h he)

theorem empuje (hp : Cota ε M) (hm : 0<M) (he : 0<ε)
    (hu : 0<u) (hv : 0<v) (hc : 0<c) (hs : Suma (3^i*u) (2^j*v) c) :
    (2:ℝ)^j ≤ M*(6*u*c:ℝ)*(6*u*v*c:ℝ)^ε := by
  obtain ⟨g,x,y,z,hg,hx,hy,hz,hcop,hs⟩ := dividir hs (by positivity)
  have h1 : 0<x := Nat.pos_of_mul_pos_left (hx ▸ (by positivity : 0<3^i*u))
  have h2 : 0<y := Nat.pos_of_mul_pos_left (hy ▸ (by positivity : 0<2^j*v))
  have h3 : 0<z := Nat.pos_of_mul_pos_left (hz ▸ hc)
  have hr := radical_union (show x∣3^i*u from ⟨g,by rw [hx,mul_comm]⟩)
    (show y∣2^j*v from ⟨g,by rw [hy,mul_comm]⟩) h3 hu hv
  have hr' : (radical (x*y*z):ℝ) ≤ 6*u*v*z := by exact_mod_cast hr
  have hz' : (z:ℝ)≤c := by exact_mod_cast (show z≤c by rw [hz]; exact Nat.le_mul_of_pos_left _ hg)
  have hw := Real.rpow_le_rpow (Nat.cast_nonneg _)
    (hr'.trans (mul_le_mul_of_nonneg_left hz' (by positivity))) he.le
  have ht := orientar hp h1 h2 h3 hs hcop
  rw [Real.rpow_add_of_nonneg (Nat.cast_nonneg _) (by norm_num) he.le,Real.rpow_one] at ht
  have hk := ht.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hr' hw (by positivity) (by positivity)) hm.le)
  have hy' : (2:ℝ)^j*v=(g:ℝ)*y := by exact_mod_cast hy
  have hz'' : (c:ℝ)=(g:ℝ)*z := by exact_mod_cast hz
  apply le_of_mul_le_mul_right _ (by positivity : 0<(v:ℝ))
  rw [hy']
  refine (mul_le_mul_of_nonneg_left hk (by positivity : 0≤(g:ℝ))).trans ?_
  rw [hz'']
  ring_nf
  exact le_rfl

theorem resonancia (hv : 0<v) (hs : Suma (3^i*u) (2^j*v) 0) :
    2^j≤u := by
  have hh : 3^i*u=2^j*v := by unfold Suma at hs; omega
  have hu : 0<u := Nat.pos_of_mul_pos_left (by rw [hh]; positivity : 0<3^i*u)
  have hc := (show Nat.Coprime 2 3 by decide).pow j i
  exact Nat.le_of_dvd hu (hc.dvd_of_dvd_mul_left ⟨v,hh⟩)

#print axioms orientar
#print axioms empuje
#print axioms resonancia
end Camaleonas.Uniones
