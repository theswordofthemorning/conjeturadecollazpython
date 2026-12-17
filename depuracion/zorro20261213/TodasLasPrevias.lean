/- El desplazamiento vertical es exacto para cada fecha de previa,
   incluso si ya se había visitado la misma clase o el mismo número. -/
import RelojCorte
namespace PlazoHojas
open Salidas VecinasPrefijo TerminalesHuella InversaHuellas TrasladoBajadas
open VisitaFuente (Previa)
variable {b n i F : Nat}

theorem parDos (v : b%4=2) :
    Previa n (iterar (i+1) (2*b+1)) ↔ Previa n (iterar i b) := by
  have e : T (2*b+1)=3*b+2 := Salidas.paso _ (by omega)
  have p : T (3*b+2)=(3*b+2)/2 := Salidas.paso _ (by omega)
  have q : T b=b/2 := Salidas.paso _ (by omega)
  have w : T (T (3*b+2))=T (T b) := by
    rw [p,q]
    unfold T; split <;> split <;> omega
  rw [abrir,e]
  match i with
  | 0 =>
    change Previa n (3*b+2) ↔ Previa n b
    unfold Previa
    omega
  | 1 =>
    change Previa n (T (3*b+2)) ↔ Previa n (T b)
    rw [p,q]
    unfold Previa
    omega
  | i+2 =>
    rw [abrir,abrir,abrir,abrir,w]

theorem todas (f : FinImpar b F) (m : F%4=3) :
    Previa n (iterar (i+1) (2*b+1)) ↔ Previa n (iterar i b) := by
  induction i generalizing b with
  | zero =>
    by_cases v : b%2=1
    · change Previa n (T (2*b+1)) ↔ Previa n b
      have e : T (2*b+1)=3*b+2 := Salidas.paso _ (by omega)
      exact ⟨fun h => False.elim (VisitaFuente.imparLibre (by omega) _ h),
        fun h => False.elim (VisitaFuente.imparLibre v _ h)⟩
    have e : FinImpar b (b+1) := ⟨0,b+1,by simp,by omega,by simp⟩
    have := unico f e
    exact parDos (by omega)
  | succ i ih =>
    by_cases v : b%2=1
    · rw [abrir,show T (2*b+1)=2*T b+1 by unfold T; split <;> split <;> omega]
      conv => rhs; rw [abrir]
      exact ih (finSiguiente v f)
    have e : FinImpar b (b+1) := ⟨0,b+1,by simp,by omega,by simp⟩
    have := unico f e
    exact parDos (by omega)

end PlazoHojas
#print axioms PlazoHojas.todas
