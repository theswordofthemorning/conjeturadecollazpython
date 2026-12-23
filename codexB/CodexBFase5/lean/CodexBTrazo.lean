import CodexBVentanaTernaria

/- Codex B · Un camino con un solo paso impar tiene una posición
   libre i. La ecuación 2^d y=2^i+3x lo caracteriza en ambos sentidos. -/
namespace CodexBTrazo
open Salidas Reinicios
variable {x y z i j d n w v : ℕ}

def Trazo (d w x y : ℕ) := iterar d x=y ∧ peso d x=w
instance (d w x y : ℕ) : Decidable (Trazo d w x y) := by unfold Trazo;infer_instance

theorem junta (p : Trazo d w x y) (h : Trazo n v y z) : Trazo (d+n) (w+v) x z := by
  rw [Trazo,sumar,Cota.sumaPeso,p.1,p.2,h.1,h.2]
  exact ⟨rfl,rfl⟩

theorem corta (h : Trazo (d+n) w x y) :
    Trazo n (peso n (iterar d x)) (iterar d x) y ∧ peso d x+peso n (iterar d x)=w :=
  ⟨⟨(sumar d n x).symm.trans h.1,rfl⟩,(Cota.sumaPeso d n x).symm.trans h.2⟩

theorem cota (d x : ℕ) : peso d x≤d := by
  induction d generalizing x with
  | zero => exact le_rfl
  | succ d h => rw [peso];have := h (T x);omega

theorem nulo (d : ℕ) : Trazo d 0 x y ↔ x=2^d*y := by
  induction d generalizing x with
  | zero => simp [Trazo,peso,iterar]
  | succ d h =>
    constructor
    · rintro ⟨f,g⟩
      rw [peso] at g
      have := (h (x:=T x)).mp ⟨f,by omega⟩
      rw [pow_succ',mul_assoc]
      unfold T at this
      split at this <;> omega
    rintro rfl
    rw [pow_succ',mul_assoc]
    have a := (h (x:=2^d*y)).mpr rfl
    rw [Trazo,iterar,peso,show T (2*(2^d*y))=2^d*y by simp [T],a.1,a.2]
    simp

theorem ecuacion (h : Trazo d 1 x y) : ∃ i<d, 2^d*y=2^i+3*x := by
  induction d generalizing x with
  | zero => simp [Trazo,peso] at h
  | succ d ih =>
    obtain ⟨f,g⟩ := h
    rw [peso] at g
    by_cases t : x%2=1
    · have u := (nulo d (x:=T x) (y:=y)).mp ⟨f,by omega⟩
      refine ⟨0,by omega,?_⟩
      rw [pow_succ',mul_assoc,pow_zero]
      unfold T at u
      split at u <;> omega
    obtain ⟨i,l,e⟩ := ih (x:=T x) ⟨f,by omega⟩
    refine ⟨i+1,by omega,?_⟩
    rw [pow_succ',mul_assoc,pow_succ']
    unfold T at e
    split at e <;> omega

theorem construye (l : i<d) (e : 2^d*y=2^i+3*x) : Trazo d 1 x y := by
  induction i generalizing d x with
  | zero =>
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
    rw [pow_succ',mul_assoc,pow_zero] at e
    have h : x%2=1 := by omega
    have f := (nulo d (x:=T x) (y:=y)).mpr (by unfold T;split <;> omega)
    exact ⟨f.1,by rw [peso,f.2,h]⟩
  | succ i ih =>
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
    rw [pow_succ',mul_assoc,pow_succ'] at e
    have h : x%2=0 := by omega
    have f := ih (d:=d) (x:=T x) (by omega) (by unfold T;split <;> omega)
    exact ⟨f.1,by rw [peso,f.2,h]⟩

end CodexBTrazo

#print axioms CodexBTrazo.junta
#print axioms CodexBTrazo.nulo
#print axioms CodexBTrazo.ecuacion
#print axioms CodexBTrazo.construye

