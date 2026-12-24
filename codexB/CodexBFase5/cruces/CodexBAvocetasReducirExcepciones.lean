import CodexBAvocetasTodasLasExcepciones

/- Codex B · R682 · Avocetas. En coordenadas derechas se puede quitar una vuelta de dos niveles o quitar seis mitades. Se conserva exactamente el indicador. -/
namespace CodexBAvocetasReducirExcepciones
open CodexBAvocetasReflejo (retro menos)
open CodexBAvocetasPesoReflejado (cuenta sigue)
open CodexBAvocetasDosBordes
open CodexBAvocetasTodasLasExcepciones (traslado)

variable {j y d i : ℕ}

def Nueva (d j : ℕ) := Derecha d j ∧ (∀ b, d=b+2 → ¬Derecha b j) ∧ (∀ t, j≠64*t+35)

theorem baja (d y : ℕ) : y≤2^d*retro d y := by
  induction d generalizing y with
  | zero => simp [retro]
  | succ d ih =>
    have b : y≤2*menos y := by unfold menos;split <;> omega
    rw [pow_succ',retro,mul_assoc]
    exact b.trans (Nat.mul_le_mul_left _ (ih _))

theorem entra (g : Derecha d j) : j<2^d := by
  have b := baja (d+1) (W j)
  rw [g.1,mul_one,pow_succ,W] at b
  omega

theorem existe (d j : ℕ) :
    Derecha d j ↔ ∃ i, Espejo d i j ∧ Adicional d i 0 := by
  constructor
  · intro g
    have b := entra g
    have f : Espejo d (2^d-1-j) j := by unfold Espejo;omega
    exact ⟨_,f,(adicional f 0).mpr ⟨rfl,g⟩⟩
  rintro ⟨i,f,u⟩
  exact ((adicional f 0).mp u).2

theorem duplica (k d y : ℕ) :
    retro (k+d) (2^k*y)=retro d y ∧ cuenta (k+d) (2^k*y)=cuenta d y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,Nat.succ_add,retro,cuenta,show menos (2*(2^k*y))=2^k*y by
      unfold menos;split <;> omega,show 2*(2^k*y)%2=0 by omega,zero_add]
    exact ih

theorem seis (d j : ℕ) : Derecha (d+6) (64*j+35) ↔ Derecha d j := by
  have a : W (64*j+35)=2^6*W j := by unfold W;ring
  rw [Derecha,a,show d+6+1=6+(d+1) by omega,(duplica ..).1,(duplica ..).2]
  rfl

theorem dos (g : Derecha d j) : Derecha (d+2) j := by
  have f := sigue g.1 2
  have b := g.2
  rw [Derecha,show d+2+1=d+1+2 by omega,f.1,f.2]
  exact ⟨rfl,by omega⟩

theorem izquierda (f : Espejo d i j) : Espejo (d+6) (64*i+28) (64*j+35) := by
  unfold Espejo at *
  rw [pow_add]
  omega

theorem origen (g : Derecha d j) : Nueva d j ∨
    (∃ b, d=b+2 ∧ Derecha b j) ∨ (∃ b t, d=b+6 ∧ j=64*t+35 ∧ Derecha b t) := by
  by_cases p : ∀ b, d=b+2 → ¬Derecha b j
  · by_cases h : ∀ t, j≠64*t+35
    · exact Or.inl ⟨g,p,h⟩
    push Not at h
    obtain ⟨t,rfl⟩ := h
    have z := entra g
    have b : 6≤d := by
      by_contra! l
      have a := Nat.pow_le_pow_right (by decide : 0<2) (show d≤5 by omega)
      omega
    obtain ⟨k,v⟩ := Nat.exists_eq_add_of_le b
    rw [show d=k+6 by omega] at g
    exact Or.inr (Or.inr ⟨k,t,by omega,rfl,(seis ..).mp g⟩)
  push Not at p
  exact Or.inr (Or.inl p)

end CodexBAvocetasReducirExcepciones
#print axioms CodexBAvocetasReducirExcepciones.baja
#print axioms CodexBAvocetasReducirExcepciones.entra
#print axioms CodexBAvocetasReducirExcepciones.existe
#print axioms CodexBAvocetasReducirExcepciones.duplica
#print axioms CodexBAvocetasReducirExcepciones.seis
#print axioms CodexBAvocetasReducirExcepciones.dos
#print axioms CodexBAvocetasReducirExcepciones.izquierda
#print axioms CodexBAvocetasReducirExcepciones.origen
