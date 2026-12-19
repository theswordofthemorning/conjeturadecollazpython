import ReservaMovil

/-!
  De la igualdad de pendientes de dos formas a una familia efectiva.
  Basta fijar el residuo de la primera entrada módulo 2^i. El segundo
  se conserva automáticamente, aunque los plazos no coincidan.
-/
namespace Escalas
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power RelojesLibres Auditoria Ritmo
open scoped Classical
noncomputable section
variable {a b c d u x y h k H i j : ℕ} {S : Finset ℕ}
variable {v m r s t : ℕ}

theorem traslada (x i m : ℕ) :
    advance (x+2^i*m) i = advance x i+3^oddCount x i*m ∧
    oddCount (x+2^i*m) i = oddCount x i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    obtain ⟨h1,h2⟩ := Rival.address (x+2^i*m) i
    change advance _ i = advance _ i+_ at h1
    rw [h1,h2,ih.1,ih.2,Nat.mul_succ]
    exact ⟨by omega,rfl⟩

theorem desplazamiento (h : y ≡ x [MOD 2^i]) :
    oddCount y i = oddCount x i ∧
    2^i*advance y i+3^oddCount x i*x = 2^i*advance x i+3^oddCount x i*y := by
  have he (x y : ℕ) (h : x≤y) (hm : y ≡ x [MOD 2^i]) :
      oddCount y i = oddCount x i ∧
      2^i*advance y i+3^oddCount x i*x = 2^i*advance x i+3^oddCount x i*y := by
    obtain ⟨k,hk⟩ := hm.symm.dvd'
    have he : y=x+2^i*k := by omega
    rw [he,(traslada _ _ _).1,(traslada _ _ _).2]
    exact ⟨rfl,by ring⟩
  rcases le_total x y with hl|hl
  · exact he _ _ hl h
  obtain ⟨heq,hd⟩ := he _ _ hl h.symm
  rw [heq]
  exact ⟨rfl,hd.symm⟩

theorem misma_base (he : Iguales a x i c y j)
    (hv : a*v ≡ a*u [MOD 2^i]) : c*v ≡ c*u [MOD 2^j] := by
  have hu := ((hv.mul_left (3^oddCount x i)).mul_left' (2^j))
  have change_eq (t : ℕ) :
      2^j*(3^oddCount x i*(a*t))=2^i*(3^oddCount y j*(c*t)) := by
    calc
      _ = a*3^oddCount x i*2^j*t := by ring
      _ = c*3^oddCount y j*2^i*t := by rw [show a*3^oddCount x i*2^j = _ from he]
      _ = _ := by ring
  rw [change_eq,change_eq,mul_comm (2^j)] at hu
  have hc : (2^j).Coprime (3^oddCount y j) :=
    (Nat.coprime_two_right.mpr ((by decide : Odd 3).pow)).symm.pow_left j
  exact Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.mul_left_cancel' (by positivity) hu)

theorem misma_cita (he : Iguales a (a*u+b) i c (c*u+d) j)
    (hc : advance (a*u+b) i = advance (c*u+d) j)
    (hv : a*v ≡ a*u [MOD 2^i]) :
    advance (a*v+b) i = advance (c*v+d) j ∧
    clock (a*v+b) i = clock (a*u+b) i ∧ clock (c*v+d) j = clock (c*u+d) j := by
  have h1 := desplazamiento (hv.add_right b)
  have h2 := desplazamiento ((misma_base he hv).add_right d)
  refine ⟨?_,by rw [clock,clock,h1.1],by rw [clock,clock,h2.1]⟩
  apply Nat.eq_of_mul_eq_mul_left (show (0:ℕ)<2^i*2^j by positivity)
  have h3 := congrArg (fun z : ℕ => 2^j*z) h1.2
  have h4 := congrArg (fun z : ℕ => 2^i*z) h2.2
  unfold Iguales at he
  rw [hc] at h3
  linarith only [h3,h4,congrArg (fun t : ℕ => t*u) he,congrArg (fun t : ℕ => t*v) he]

theorem familia_T (hu : cumple u) (ha : admite h u) (hc : coef h a b) (hd : coef h c d)
    (hi : Temprano (E h u) u i) (hj : Temprano (E h u) u j)
    (he : advance (a*u+b) i=advance (c*u+d) j) (hv : a*v ≡ a*u [MOD 2^i]) :
    advance (a*v+b) i=advance (c*v+d) j :=
  (misma_cita (aplica hu ha hc hd hi hj he) he hv).1

end
#print axioms traslada
#print axioms desplazamiento
#print axioms misma_base
#print axioms misma_cita
#print axioms familia_T
end Escalas
