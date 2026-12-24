import CodexBAvocetasCuatroEnProgresion

/- Codex B · R767 · Avocetas. Si una pendiente de reunión usa al menos tres doses, ninguna otra pareja puede compartir la misma progresión límite, incluso con los dos relojes iguales. -/
namespace CodexBAvocetasLaProgresionImposible
open CodexBAvocetasUnaSolaPotenciaDeDos (Razon)
open CodexBAvocetasCuatroEnProgresion
variable {a h p q r s n u : ℕ}

theorem ocho (l : 3≤n) (e : 3^u*punto a h p=2^n*punto a h q) : 8∣punto a h p := by
  have f := Nat.Coprime.pow_left u (by decide : Nat.Coprime 3 8)
  apply f.symm.dvd_of_dvd_mul_left
  rw [e]
  exact dvd_mul_of_dvd_left (pow_dvd_pow 2 l) _

theorem bordes (o : ¬2∣h) (t : p≤3) (b : 8∣punto a h p) (l : a≤h)
    (e : 3^u*punto a h p=2^n*punto a h q) (v : p≠q) : 0<a ∧ a<h := by
  unfold punto at b e
  have k : 0<h := by omega
  have g : a≠0 := by
    rintro rfl
    interval_cases p <;> simp only [Nat.mul_zero,Nat.zero_add] at b e
    · have z : 0<2^n*(h*q) := by
        have : 0<q := by omega
        positivity
      omega
    all_goals omega
  have w : a≠h := by
    rintro rfl
    interval_cases p <;> omega
  omega

theorem descarta (c : Cuatro p q r s) (l : 3≤n) (o : ¬2∣h) (z : a≤h)
    (t : 0<u → ¬3∣h) (e : 3^u*punto a h p=2^n*punto a h q)
    (v : Razon (punto a h r) (punto a h s)) : False := by
  obtain ⟨lp,lq,lr,ls,pq,pr,ps,qr,qs⟩ := c
  have d := ocho l e
  obtain ⟨x,y⟩ := bordes o lp d z e pq
  have f : 4∣punto a h p := dvd_trans (by decide : 4∣8) d
  have m := otras lp (by omega) pr o f
  have b := otras lp ls ps o f
  rcases Nat.eq_zero_or_pos r with rfl|w
  · have hq : 0<q := by omega
    have hu : 0<u := by
      by_contra! g
      rw [show u=0 by omega,pow_zero,one_mul] at e
      have low : 8*punto a h q≤punto a h p := by
        rw [e]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) l)
      have a₁ := Nat.le_mul_of_pos_right h hq
      have a₂ := Nat.mul_le_mul_left h lp
      unfold punto at low
      omega
    have z₁ : 3∣punto a h q := by
      have k := Nat.Coprime.pow_left n (by decide : Nat.Coprime 2 3)
      apply k.symm.dvd_of_dvd_mul_left
      rw [←e]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    exact cero y lr m b v (tercio lq ls qs (t hu) z₁ hq lr)
  exact ultimos x y w lr ls m b v

end CodexBAvocetasLaProgresionImposible
#print axioms CodexBAvocetasLaProgresionImposible.ocho
#print axioms CodexBAvocetasLaProgresionImposible.bordes
#print axioms CodexBAvocetasLaProgresionImposible.descarta
