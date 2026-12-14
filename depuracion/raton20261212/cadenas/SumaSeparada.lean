/- La misma separación por valoración sirve para exponentes en 3
   dentro de cada fila y para los tiempos en 2 entre filas. -/
import RelacionesSeparadas
namespace Camaleonas.Intervalos
open Salidas Subespacios Finset
variable {p d : ℕ} {S : Finset ℕ} {c : ℕ → ℤ} {f : ℕ → ℕ}

def Salto (S : Finset ℕ) (d : ℕ) := ∀ i ∈ S, ∀ j ∈ S, i<j → i+d≤j

theorem suma_separada (hp : 0<p) (hs : Salto S d)
    (hf : ∀ i ∈ S, f i≠0)
    (hv : ∀ i ∈ S, ∀ j ∈ S, i<j → Nat.Coprime p (f i))
    (hc : ∀ i ∈ S, (c i).natAbs<p^d) (hz : ∃ i ∈ S, c i≠0) :
    (∑ i ∈ S, c i * ↑(p^i*f i))≠0 := by
  let U := S.filter fun i => c i≠0
  have hU : U.Nonempty := by
    obtain ⟨i,hi,hh⟩ := hz
    exact ⟨i,mem_filter.mpr ⟨hi,hh⟩⟩
  let t := U.min' hU
  obtain ⟨ht,he⟩ := mem_filter.mp (min'_mem U hU : t ∈ U)
  intro h
  let g : ℕ → ℤ := fun i => c i * ↑(p^i*f i)
  have hh : ∑ i ∈ U, g i=0 := by
    rw [sum_subset (filter_subset _ S) (fun i hi hi' => by
      have hci : c i=0 := by by_contra e; exact hi' (mem_filter.mpr ⟨hi,e⟩)
      simp [g,hci])]
    exact h
  rw [←add_sum_erase U g (min'_mem U hU : t ∈ U)] at hh
  change g t + (∑ i ∈ U.erase t, g i)=0 at hh
  have hx : g t≠0 := mul_ne_zero he (by exact_mod_cast mul_ne_zero (pow_ne_zero t hp.ne') (hf t ht))
  have hne : (U.erase t).Nonempty := by
    by_contra! hu
    simp [hu,hx] at hh
  have hl (i : ℕ) (hi : i ∈ U.erase t) : i ∈ S ∧ t < i := by
    obtain ⟨ha,hb⟩ := mem_erase.mp hi
    exact ⟨(mem_filter.mp hb).1,lt_of_le_of_ne (min'_le U i hb) (Ne.symm ha)⟩
  have hd : (↑(p^(t+d)):ℤ) ∣ g t := by
    rw [eq_neg_of_add_eq_zero_left hh,dvd_neg]
    apply dvd_sum
    intro i hi
    obtain ⟨hw,hj⟩ := hl i hi
    have hk : p^(t+d) ∣ p^i*f i :=
      dvd_mul_of_dvd_left (pow_dvd_pow _ (hs t ht i hw hj)) _
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hk) _
  unfold g at hd
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
    pow_add,mul_left_comm] at hd
  have hw := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hp) hd
  obtain ⟨j,hj⟩ := hne
  obtain ⟨ha,hb⟩ := hl j hj
  have hu := ((hv t ht j ha hb).pow_left d).dvd_of_dvd_mul_right hw
  exact (hc t ht).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr he) hu)

#print axioms suma_separada
end Camaleonas.Intervalos
