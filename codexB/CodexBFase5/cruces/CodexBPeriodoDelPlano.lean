import CodexBPlanoDeLasUniones

/- Codex B · R181. El periodo de las posiciones en la recta
   es exactamente 589824 y no sólo un divisor de este número. -/
namespace CodexBPeriodoDelPlano
open CodexBEncuentroDieciseis (viajero en)
open CodexBTodasLasUniones (Union Sitio sitio propio)
open CodexBPlanoDeLasUniones (periodo mapa)
variable {x y m n : ℕ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 55000

def Periodo (m : ℕ) := ∀ z, Union (z+m) ↔ Union z

theorem multiplo (p : Periodo m) (k : ℕ) : Periodo (m*k) := by
  induction k with
  | zero => simp [Periodo]
  | succ k ih =>
    intro z
    rw [Nat.mul_succ,←add_assoc]
    exact (p _).trans (ih _)

theorem modulo (p : Periodo m) (q : Periodo n) : Periodo (n%m) := by
  intro z
  have h := multiplo p (n/m) (z+n%m)
  rw [add_assoc,Nat.mod_add_div] at h
  exact h.symm.trans (q _)

theorem comun (p : Periodo m) (q : Periodo n) : Periodo (m.gcd n) := by
  induction m,n using Nat.gcd.induction with
  | H0 n => rwa [Nat.gcd_zero_left]
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    exact ih (modulo p q) p

theorem mitad : ¬Periodo 294912 := by
  intro h
  have a : viajero 91 := by unfold viajero;decide +kernel
  have b : ¬viajero 295003 := by unfold viajero;decide +kernel
  have f := mapa.mp ((h 91).mpr (propio a (by decide)))
  exact (show ¬(Sitio (91+294912) ∨ (viajero (91+294912) ∧ (91+294912)%3≠0) ∨
    ((91+294912)%9=5 ∧ viajero ((2*(91+294912)-1)/3))) by
      rintro (u|⟨v,_⟩|⟨u,_⟩)
      · exact (show ¬Sitio (91+294912) by unfold Sitio;decide) u
      · exact b v
      exact absurd u (by decide)) f

theorem tercio : ¬Periodo 196608 := by
  intro h
  have f := mapa.mp ((h 2).mpr (sitio (Or.inl rfl)))
  rcases f with u|⟨v,_⟩|⟨_,v⟩
  · exact (show ¬Sitio (2+196608) by unfold Sitio;decide) u
  · have := CodexBNudoDeV.cuatro (en v);omega
  have := CodexBNudoDeV.cuatro (en v)
  omega

theorem reduce (p : Periodo m) (e : 589824=m*n) : n=1 := by
  by_contra f
  obtain ⟨r,h,u⟩ := Nat.exists_prime_and_dvd f
  have g : r∣2^16*3^2 := by
    rw [show 2^16*3^2=589824 by decide,e]
    exact dvd_mul_of_dvd_right u _
  obtain ⟨k,t⟩ := u
  rw [t,mul_left_comm] at e
  rcases h.dvd_mul.mp g with v|v
  · have a := h.dvd_of_dvd_pow v
    have b := (Nat.prime_two.eq_one_or_self_of_dvd r a).resolve_left h.ne_one
    rw [b] at e
    exact mitad (by rw [show 294912=m*k by omega];exact multiplo p k)
  have a := h.dvd_of_dvd_pow v
  have b := (Nat.prime_three.eq_one_or_self_of_dvd r a).resolve_left h.ne_one
  rw [b] at e
  exact tercio (by rw [show 196608=m*k by omega];exact multiplo p k)

theorem exacto : Periodo m ↔ 589824∣m := by
  refine ⟨fun p=>?_,fun ⟨k,e⟩=>by rw [e];exact multiplo periodo k⟩
  obtain ⟨n,e⟩ := Nat.gcd_dvd_right m 589824
  rw [reduce (comun p (show Periodo 589824 from periodo)) e,mul_one] at e
  exact e.symm ▸ Nat.gcd_dvd_left m 589824

end CodexBPeriodoDelPlano
#print axioms CodexBPeriodoDelPlano.multiplo
#print axioms CodexBPeriodoDelPlano.comun
#print axioms CodexBPeriodoDelPlano.mitad
#print axioms CodexBPeriodoDelPlano.tercio
#print axioms CodexBPeriodoDelPlano.reduce
#print axioms CodexBPeriodoDelPlano.exacto
