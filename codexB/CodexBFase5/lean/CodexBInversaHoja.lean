import CodexBSiete

/- Codex B · Retroceso exacto desde un sitio del atajo. Se comprueba
   la imposibilidad de alcanzar 196 a reloj 12 desde una hoja.
   La obstrucción sigue en toda una progresión de destinos. -/
namespace CodexBInversaHoja
open Salidas CodexBHojaV
variable {x y d n : ℕ}

def llega (d y : ℕ) := ∃ x, Hoja x ∧ iterar d x=y

def busca : ℕ → ℕ → Bool
  | 0,y => decide (y%6=3)
  | d+1,y => busca d (2*y) || (decide (y%3=2) && busca d ((2*y-1)/3))

theorem paso (d y : ℕ) :
    llega (d+1) y ↔ llega d (2*y) ∨ (y%3=2 ∧ llega d ((2*y-1)/3)) := by
  constructor
  · rintro ⟨x,p,g⟩
    rw [CodexBVisita.paso] at g
    unfold T at g
    split at g
    · exact .inl ⟨x,p,by omega⟩
    exact .inr ⟨by omega,x,p,by omega⟩
  rintro (⟨x,p,g⟩|⟨t,x,p,g⟩)
  · exact ⟨x,p,by rw [CodexBVisita.paso,g];unfold T;split <;> omega⟩
  exact ⟨x,p,by rw [CodexBVisita.paso,g];unfold T;split <;> omega⟩

theorem exacta (d y : ℕ) : busca d y=true ↔ llega d y := by
  induction d generalizing y with
  | zero => simp [llega,iterar,busca,Hoja]
  | succ d h => simp only [busca,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,paso,h]

theorem solo (h : llega (d+1) y) : y%3≠0 := by
  obtain ⟨x,p,rfl⟩ := h
  change iterar d (T x)%3≠0
  apply sin_tres
  unfold Hoja at p
  unfold T
  split <;> omega

theorem periodicidad (d y n : ℕ) : llega d (y+6*3^d*n) ↔ llega d y := by
  induction d generalizing y n with
  | zero => simp [llega,iterar,Hoja]
  | succ d h =>
    have a : 2*(y+6*3^(d+1)*n)=2*y+6*3^d*(2*3*n) := by ring
    have u : (y+6*3^(d+1)*n)%3=y%3 := by rw [pow_succ];ring_nf;omega
    rw [paso,paso d y,a,h,u]
    refine or_congr Iff.rfl (and_congr_right (fun t=>?_))
    have e : (2*(y+6*3^(d+1)*n)-1)/3=(2*y-1)/3+6*3^d*(2*n) := by
      rw [pow_succ];ring_nf;omega
    rw [←a,e,h]

theorem falta (n : ℕ) : ¬llega 12 (196+6*3^12*n) := by
  rw [periodicidad,←exacta]
  decide +kernel

end CodexBInversaHoja

#print axioms CodexBInversaHoja.exacta
#print axioms CodexBInversaHoja.periodicidad
#print axioms CodexBInversaHoja.falta

