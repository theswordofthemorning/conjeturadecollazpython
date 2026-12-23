import CodexBMedioPorPar

/- Codex B · Las primeras 17 posiciones de todos los viajeros
   evitan dos progresiones de paso potencia de tres. -/
namespace CodexBDosHuecosDeTritos
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero en)
open CodexBMedioPorPar (cota paso)
open CodexBCorteDeLaRed (libre)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y v j z : ℕ}

theorem restos (p : viajero y) : y%4=3 ∧ (y+1)%3≠0 ∧ (2*y+1)%9≠0 := by
  have r := (CodexBArranque.rasgo (CodexBPadresAltos.todas p)).2.1
  exact ⟨CodexBNudoDeV.cuatro (en p),by omega,by omega⟩

theorem estrecho (p : viajero y) (u : j≤16) (a : 4∣v) (b : 3∣v)
    (l : 2^j*iterar j y ≤ 3^peso j y*v)
    (h : 3^peso j y*v ≤ 2^j*(iterar j y+1)) : False := by
  have g := Nat.le_of_mul_le_mul_left ((BasesPadres.cota j y).trans l) (by positivity)
  have f := Nat.lt_of_mul_lt_mul_left (h.trans_lt (cota p u))
  obtain ⟨t,w,_⟩ := restos p
  omega

theorem menos_uno (p : viajero y) (u : j≤16) :
    ¬3^(peso j y+1) ∣ iterar j y+1 := by
  intro h
  obtain ⟨a,b,_⟩ := restos p
  by_cases l : j<2
  · interval_cases j <;> simp only [iterar,peso,add_zero] at h
    · norm_num at h
      omega
    rw [show y%2=1 by omega,T] at h
    norm_num at h
    split at h <;> omega
  obtain ⟨k,f⟩ := h
  rw [pow_succ] at f
  have d : 4∣2^j := Nat.pow_dvd_pow 2 (by omega : 2≤j)
  have e : 3^peso j y*(2^j*(3*k))=2^j*(iterar j y+1) := by rw [f];ring
  exact estrecho p u (dvd_mul_of_dvd_left d _)
    (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    (e ▸ Nat.mul_le_mul_left _ (Nat.le_succ _)) e.le

theorem impar (a : x%2=1) : ¬3 ∣ 2*T x+1 := by
  rw [T]
  split <;> omega

set_option maxHeartbeats 1200000 in
theorem medio (p : viajero y) (u : j≤16) :
    ¬3^16∣2*iterar j y+1 := by
  intro h
  obtain ⟨a,_,b⟩ := restos p
  have d : 3∣2*iterar j y+1 := dvd_trans (show 3∣3^16 by decide) h
  cases j with
  | zero =>
    have := dvd_trans (show 9∣3^16 by decide) h
    rw [iterar] at this
    omega
  | succ i =>
    obtain ⟨g,t⟩ := paso i y
    rw [g] at d
    have e : iterar i y%2=0 := by
      rcases Nat.mod_two_eq_zero_or_one (iterar i y) with w|w
      · exact w
      exact (impar w d).elim
    have l : 2 ≤ i := by
      by_contra! f
      interval_cases i <;> simp only [iterar] at e
      · omega
      rw [T] at e
      split at e <;> omega
    have r : peso (i+1) y+1≤16 := by
      rw [t,e,add_zero]
      exact (Nat.succ_le_succ (CodexBTrazo.cota i y)).trans u
    obtain ⟨k,f⟩ := dvd_trans (Nat.pow_dvd_pow 3 r) h
    rw [pow_succ] at f
    have v : 3^peso (i+1) y*(2^i*(3*k))=2^i*(2*iterar (i+1) y+1) := by rw [f];ring
    apply estrecho p u (dvd_mul_of_dvd_left (show 4∣2^i from Nat.pow_dvd_pow 2 l) (3*k))
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    · rw [v,pow_succ',mul_assoc 2,mul_left_comm 2]
      exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    rw [v,pow_succ',mul_assoc 2,mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)

theorem dos (a : 3^17∣z+1 ∨ 3^16∣2*z+1) : libre 17 z := by
  intro y p j e
  by_contra! h
  subst z
  rcases a with g|g
  · have b := CodexBTrazo.cota j y
    exact menos_uno p (by omega) (dvd_trans (Nat.pow_dvd_pow 3 (by omega)) g)
  exact medio p (by omega) g

end CodexBDosHuecosDeTritos
#print axioms CodexBDosHuecosDeTritos.menos_uno
#print axioms CodexBDosHuecosDeTritos.medio
#print axioms CodexBDosHuecosDeTritos.dos
