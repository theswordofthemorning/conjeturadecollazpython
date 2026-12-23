import CodexBPeriodoDeReserva

/- Codex B · Dos índices prueban la necesidad de las últimas
   cifras del período común. El argumento del máximo común
   divisor es el mismo de CodexBPeriodoMinimo, aplicado al permiso. -/
namespace CodexBMinimoDeReserva
open CodexBPeriodoDeReserva CodexBArranque
open CodexBLectorDeReserva (usa lector)
variable {a b k d : ℕ}
set_option maxRecDepth 60000
set_option maxHeartbeats 60000000

theorem bit : ¬Periodo (D/2) := by
  intro h
  have g := h 32103 (by rw [Padre];decide +kernel) 2580608120219172
  rw [←lector,←lector] at g
  exact (by decide +kernel : ¬(usa (P 32103 2580608120219172)=true ↔
    usa (P 32103 (2580608120219172+D/2))=true)) g

theorem trito : ¬Periodo (D/3) := by
  intro h
  have g := h 247527 (by rw [Padre];decide +kernel) 40597136478786
  rw [←lector,←lector] at g
  exact (by decide +kernel : ¬(usa (P 247527 40597136478786)=true ↔
    usa (P 247527 (40597136478786+D/3))=true)) g

theorem multiplo (p : Periodo a) (h : a∣b) : Periodo b := by
  obtain ⟨k,rfl⟩ := h
  intro r e t
  induction k with
  | zero => rw [mul_zero,add_zero]
  | succ k ih =>
    rw [Nat.mul_succ,←add_assoc]
    exact ih.trans (p r e _)

theorem resto (p : Periodo a) (q : Periodo b) : Periodo (b%a) := by
  have h := multiplo p (dvd_mul_right a (b/a))
  intro r e t
  have f := h r e (t+b%a)
  rw [add_assoc,Nat.mod_add_div] at f
  exact (q r e t).trans f.symm

theorem comun (p : Periodo a) (q : Periodo b) : Periodo (Nat.gcd a b) := by
  induction a,b using Nat.gcd.induction with
  | H0 n => rwa [Nat.gcd_zero_left]
  | H1 m n _ ih => rw [Nat.gcd_rec];exact ih (resto p q) p

theorem primo (p : Nat.Prime k) (h : k∣D) : k=2 ∨ k=3 := by
  rw [D,p.dvd_mul] at h
  rcases h with e|e
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq p Nat.prime_two).mp (p.dvd_of_dvd_pow e))
  exact Or.inr ((Nat.prime_dvd_prime_iff_eq p Nat.prime_three).mp (p.dvd_of_dvd_pow e))

theorem divisor (p : Periodo d) (h : d∣D) : D=d := by
  obtain ⟨u,f⟩ := h
  by_cases e : u=1
  · rwa [e,mul_one] at f
  obtain ⟨k,g,l⟩ := Nat.exists_prime_and_dvd e
  have b : k∣D := f.symm ▸ dvd_mul_of_dvd_right l d
  have y : d∣D/k := by
    rw [Nat.dvd_div_iff_mul_dvd b,mul_comm k,f]
    exact Nat.mul_dvd_mul_left d l
  have t := multiplo p y
  rcases primo g b with rfl|rfl
  · exact (bit t).elim
  exact (trito t).elim

theorem exacto : Periodo d ↔ D∣d := by
  refine ⟨fun h=>?_,multiplo periodo⟩
  have f := divisor (comun h periodo) (Nat.gcd_dvd_right _ _)
  exact f.symm ▸ Nat.gcd_dvd_left d D

theorem minimo (p : Periodo d) (l : 0<d) : 2^44*3^13≤d :=
  Nat.le_of_dvd l (exacto.mp p)

end CodexBMinimoDeReserva
#print axioms CodexBMinimoDeReserva.bit
#print axioms CodexBMinimoDeReserva.trito
#print axioms CodexBMinimoDeReserva.exacto
#print axioms CodexBMinimoDeReserva.minimo
