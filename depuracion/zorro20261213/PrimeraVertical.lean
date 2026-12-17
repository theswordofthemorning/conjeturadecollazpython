/- V preserva el índice de la primera visita y añade un paso al
   remontarla. Las dos formas previas son necesarias en el borde par. -/
import PrimeraPrevia
namespace VisitaFuente
open Salidas VecinasPrefijo TerminalesHuella InversaHuellas TrasladoBajadas
variable {x a b n i F : Nat}

def Libre (x : Nat) := ∀ n, ¬Previa n x

theorem imparLibre (h : x%2=1) : Libre x := fun _ p => by have := par p; omega

theorem cero : Primera x n 0 ↔ Previa n x :=
  ⟨fun h => h.1,fun h => ⟨h,fun _ r => by omega⟩⟩

theorem adelanta : Primera x n (i+1) ↔ Libre x ∧ Primera (T x) n i := by
  constructor
  · intro p
    refine ⟨p.2 0 (by omega),?_,?_⟩
    · rw [← abrir]; exact p.1
    intro j h m
    rw [← abrir]; exact p.2 _ (by omega) m
  rintro ⟨g,h⟩
  refine ⟨by rw [abrir]; exact h.1,?_⟩
  rintro (_|j) r m
  · exact g m
  rw [abrir]
  exact h.2 _ (by omega) m

theorem impar (g : x%2=1) : Primera x n (i+1) ↔ Primera (T x) n i := by
  rw [adelanta,and_iff_right (imparLibre g)]

theorem parDos (v : b%4=2) :
    Primera (2*b+1) n (i+1) ↔ Primera b n i := by
  have e : T (2*b+1)=3*b+2 := Salidas.paso _ (by omega)
  have p : T (3*b+2)=(3*b+2)/2 := Salidas.paso _ (by omega)
  have q : T b=b/2 := Salidas.paso _ (by omega)
  have l : ∀ n, Previa n (3*b+2) ↔ Previa n b := by
    intro n
    unfold Previa
    omega
  have r : Libre (T (3*b+2)) := by
    rw [p]
    intro n g
    unfold Previa at g
    omega
  have u : Libre (T b) := by rw [q]; exact imparLibre (by omega)
  have w : T (T (3*b+2))=T (T b) := by
    rw [p,q]
    unfold T; split <;> split <;> omega
  have y : Libre (3*b+2) ↔ Libre b :=
    ⟨fun h n a => h n ((l _).mpr a),fun h n a => h n ((l _).mp a)⟩
  rw [impar (by omega),e]
  match i with
  | 0 => rw [cero,cero,l]
  | 1 =>
    rw [adelanta,adelanta,cero,cero,y]
    exact ⟨fun h => False.elim (r _ h.2),fun h => False.elim (u _ h.2)⟩
  | i+2 =>
    simp only [adelanta,y,and_iff_right r,and_iff_right u,w]

theorem verticalExacta (f : FinImpar b F) (m : F%4=3) :
    Primera (2*b+1) n (i+1) ↔ Primera b n i := by
  induction i generalizing b with
  | zero =>
    by_cases v : b%2=1
    · rw [impar (by omega),cero,cero]
      have e : T (2*b+1)=3*b+2 := Salidas.paso _ (by omega)
      exact ⟨fun h => False.elim (imparLibre (by omega) _ h),
        fun h => False.elim (imparLibre v _ h)⟩
    have e : FinImpar b (b+1) := ⟨0,b+1,by simp,by omega,by simp⟩
    have := unico f e
    exact parDos (by omega)
  | succ i ih =>
    by_cases v : b%2=1
    · rw [impar (by omega),impar v,show T (2*b+1)=2*T b+1 by unfold T; split <;> split <;> omega]
      exact ih (finSiguiente v f)
    have e : FinImpar b (b+1) := ⟨0,b+1,by simp,by omega,by simp⟩
    have := unico f e
    exact parDos (by omega)

end VisitaFuente
#print axioms VisitaFuente.parDos
#print axioms VisitaFuente.verticalExacta
