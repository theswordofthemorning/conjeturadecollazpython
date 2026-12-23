import CodexBUltimosDeLosTrece
import CodexBBitCatorce
import CodexBCuentaPorPadre

/- Codex B · R52. Período mínimo exacto para decidir en cada padre
   si el viajero es el menor de su componente con las piezas de R50.
   Incluye los posibles períodos con otros factores primos. -/
namespace CodexBPeriodoPropio
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBRedDeOmar
open CodexBCortesPorPadre CodexBPeriodoPorPadre
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r d k u : ℕ}

theorem trito (p : Padre r) : ¬Periodo r (periodo r/3) := by
  by_cases e : opuesto r
  · rw [periodo,(dos e).1,(dos e).2]
    exact (CodexBUltimosDeLosTrece.trece p e).2
  exact CodexBTritoUniversal.trito p (by rw [cifras,ite_eq_right e])

theorem bit (p : Padre r) (h : 2∣periodo r) : ¬Periodo r (periodo r/2) := by
  rw [periodo,unidades,cifras] at h ⊢
  by_cases e : opuesto r
  · rw [ite_eq_left e,ite_eq_left e]
    exact (CodexBUltimosDeLosTrece.trece p e).1
  rw [ite_eq_right e,ite_eq_right e] at h ⊢
  by_cases l : peso 16 r=11
  · rw [ite_eq_left l]
    exact CodexBBitsDelCamino.once p l
  rw [ite_eq_right l] at h ⊢
  by_cases i : intermedio r
  · rw [ite_eq_left i]
    exact CodexBBitsDelCamino.medio p i
  rw [ite_eq_right i] at h ⊢
  by_cases b : corto r
  · rw [ite_eq_left b]
    exact CodexBBitCatorce.cuatro p b
  rw [ite_eq_right b] at h
  exact absurd h (by decide)

theorem primo (p : Nat.Prime k) (h : k∣periodo r) : k=2 ∨ k=3 := by
  rw [periodo,p.dvd_mul] at h
  rcases h with e|e
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq p Nat.prime_two).mp (p.dvd_of_dvd_pow e))
  exact Or.inr ((Nat.prime_dvd_prime_iff_eq p Nat.prime_three).mp (p.dvd_of_dvd_pow e))

theorem divisor (q : Padre r) (p : Periodo r d) (h : d∣periodo r) : periodo r=d := by
  obtain ⟨u,f⟩ := h
  by_cases e : u=1
  · rwa [e,mul_one] at f
  obtain ⟨k,g,l⟩ := Nat.exists_prime_and_dvd e
  have b : k∣periodo r := f.symm ▸ dvd_mul_of_dvd_right l d
  have y : d∣periodo r/k := by
    rw [Nat.dvd_div_iff_mul_dvd b,mul_comm k,f]
    exact Nat.mul_dvd_mul_left d l
  have t := multiplo p y
  rcases primo g b with rfl|rfl
  · exact (bit q b t).elim
  exact (trito q t).elim

theorem exacto (q : Padre r) : Periodo r d ↔ periodo r∣d := by
  refine ⟨fun h=>?_,multiplo (suficiente q)⟩
  have f := divisor q (comun h (suficiente q)) (Nat.gcd_dvd_right _ _)
  exact f.symm ▸ Nat.gcd_dvd_left d (periodo r)

theorem minimo (q : Padre r) (p : Periodo r d) (h : 0<d) : periodo r≤d :=
  Nat.le_of_dvd h ((exacto q).mp p)

theorem grupo (q : r∈CodexBCuentaPorPadre.grupo k u) :
    (∀ t, Minima (P r t) ↔ Minima (P r (t+d))) ↔ 2^k*3^u∣d := by
  obtain ⟨p,rfl,rfl⟩ := CodexBCuentaPorPadre.pertenece.mp q
  exact exacto p

end CodexBPeriodoPropio
#print axioms CodexBPeriodoPropio.trito
#print axioms CodexBPeriodoPropio.bit
#print axioms CodexBPeriodoPropio.exacto
#print axioms CodexBPeriodoPropio.minimo
#print axioms CodexBPeriodoPropio.grupo
