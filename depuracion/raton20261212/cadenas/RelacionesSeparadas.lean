/- Obstrucción 2-ádica para cualquier lista finita de subespacios.
   Se usan valores absolutos y se absorben los signos en las formas. -/
import MuestraSeparada
namespace Camaleonas.Subespacios
open Salidas TresUnos Finset
variable {x y t n d H : ℕ} {s : Finset ℕ}

def factor (n x y t : ℕ) :=
  3^(n-peso t x) * (iterar t x - iterar t y + (iterar t y - iterar t x))

def coord (n x y t : ℕ) := 2^t * factor n x y t

theorem coprimo (h : Distinta x y t) : Nat.Coprime 2 (factor n x y t) := by
  unfold Distinta at h
  unfold factor
  apply Nat.Coprime.mul_right
  · exact ((show Odd (3:ℕ) by decide).pow).coprime_two_left
  · rw [Nat.coprime_two_left,Nat.odd_iff]; omega

def Relacion (H n x y : ℕ) (s : Finset ℕ) : Prop :=
  ∃ t ∈ s, ∃ c : ℕ, 0<c ∧ c≤H ∧ ∃ f : ℕ → ℤ,
    ↑(c * coord n x y t) = ∑ u ∈ s.filter (t<·), f u * (coord n x y u : ℤ)

theorem sin_relacion (hs : Muestra x y n d 0 s) (hn : iterar n x≠iterar n y)
    (hH : H<2^d) : ¬ Relacion H n x y s := by
  rintro ⟨t,ht,c,hc,hl,f,hf⟩
  have hu := posiciones hs t ht
  rcases hu.2.2 with rfl|he
  · have hv : s.filter (t<·)=∅ := by
      ext u
      have := posiciones hs u
      simp only [mem_filter,notMem_empty,iff_false]
      exact fun h => (h.2.not_ge (this h.1).2.1)
    rw [hv,sum_empty,Int.natCast_eq_zero] at hf
    have hw : 0 < iterar t x - iterar t y + (iterar t y - iterar t x) := by omega
    exact (Nat.ne_of_gt (Nat.mul_pos hc (Nat.mul_pos (Nat.pow_pos (by decide))
      (Nat.mul_pos (Nat.pow_pos (by decide)) hw)))) hf
  have hd : 2^(t+d) ∣ c * coord n x y t := by
    rw [←Int.natCast_dvd_natCast,hf]
    apply Finset.dvd_sum
    intro u hu'
    obtain ⟨hi,hj⟩ := mem_filter.mp hu'
    have hw : 2^(t+d) ∣ coord n x y u :=
      dvd_mul_of_dvd_left (pow_dvd_pow _ (separacion hs t ht u hi hj)) _
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hw) _
  rw [pow_add,coord,mul_left_comm c] at hd
  have hw := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide : 0<2)) hd
  have hv : 2^d ∣ c := ((coprimo he).pow_left d).dvd_of_dvd_mul_right hw
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd hc hv)) (hl.trans_lt hH)

/-- La prueba escrita usa formas fijas para R fijo. La altura H
    puede elegirse ANTES de la separación d. El umbral N depende de d. -/
def SubespaciosFijos : Prop :=
  ∀ R : ℕ, ∃ H : ℕ, ∀ d : ℕ, 0<d → ∃ N : ℕ,
    ∀ {n b x y : ℕ} {s : Finset ℕ}, N≤n → 16*b≤n →
    0<x → 0<y → x<2^b → y<2^b → iterar n x≠iterar n y →
    desacuerdos n x y≤R → Muestra x y n d 0 s → Relacion H n x y s

theorem prefijos (h : SubespaciosFijos) : CotasFijas := by
  intro R
  obtain ⟨H,hh⟩ := h R
  obtain ⟨N,hN⟩ := hh (H+1) (by omega)
  refine ⟨N,?_⟩
  intro x y b n hx hy hb hc hn hs
  by_contra! hu
  obtain ⟨s,hg⟩ := construir x y (show 0<H+1 by omega) (Nat.zero_le n)
  have he : H<2^(H+1) := Nat.lt_trans (Nat.lt_succ_self H) Nat.lt_two_pow_self
  exact sin_relacion hg hn he (hN (by omega) (by omega) hx hy hb hc hn hs hg)

#check SubespaciosFijos
#print axioms coprimo
#print axioms sin_relacion
#print axioms prefijos
end Camaleonas.Subespacios
