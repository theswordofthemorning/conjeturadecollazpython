import CodexBTrece

/- Codex B · A las trece fechas hay una única obstrucción
   para traer una hoja en la misma fase de un viajero fijo. -/
namespace CodexBFaseTrece
open Salidas CodexBHojaV CodexBSincronia CodexBInversaHoja
variable {x y d : ℕ}

theorem tres (x d : ℕ) : iterar d x%3=0 ↔ 3*2^d ∣ x := by
  induction d generalizing x with
  | zero => simp [iterar,Nat.dvd_iff_mod_eq_zero]
  | succ d ih =>
    constructor
    · intro h
      have v : x=2*T x := by
        by_cases g : T x%3=0
        · unfold T at g ⊢;split <;> split at g <;> omega
        exact (sin_tres g d h).elim
      obtain ⟨k,u⟩ := (ih (T x)).mp h
      exact ⟨k,by rw [v,u];ring⟩
    rintro ⟨k,rfl⟩
    rw [show 3*2^(d+1)*k=2*(3*2^d*k) by ring,iterar,
        show T (2*(3*2^d*k))=3*2^d*k by simp [T]]
    exact (ih _).mpr ⟨k,rfl⟩

theorem fase (l : 13≤d) : (∃ q, Hoja q ∧ iterar d q=iterar d x) ↔ ¬3*2^d ∣ x := by
  change llega d (iterar d x) ↔ _
  rw [CodexBTrece.imagen l,ne_eq,tres]

theorem alcanza (p : 0<x) : ∃ q, Hoja q ∧ Coinciden x q := by
  let d := 13+x
  have u : x<3*2^d := by have := Nat.lt_two_pow_self (n:=d);omega
  obtain ⟨q,t,h⟩ := (@fase x d (by omega)).mpr (fun a=>u.not_ge (Nat.le_of_dvd p a))
  exact ⟨q,t,d,h.symm⟩

end CodexBFaseTrece

#print axioms CodexBFaseTrece.fase
#print axioms CodexBFaseTrece.alcanza

