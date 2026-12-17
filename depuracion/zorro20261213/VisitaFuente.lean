/- Una hoja s_n exige la visita física a Z_n al menos dos pasos
   después. El penúltimo tramo se conserva al invertir una bajada. -/
import RetornoFuente
namespace VisitaFuente
open Salidas VecinasPrefijo TerminalesHuella InversaHuellas FuenteTerminal
open TrasladoBajadas
variable {a b x s t n m i j F : Nat}

def Previa (n x : Nat) := x=36*n+26 ∨ x=108*n+80
def Visita (n x : Nat) := ∃ i, Previa n (iterar i x)

theorem par (g : Previa n x) : x%2=0 := by unfold Previa at g; omega

theorem seguir (h : Visita n (T x)) : Visita n x := by
  obtain ⟨i,p⟩ := h
  exact ⟨i+1,by rw [abrir]; exact p⟩

theorem verticalPar (g : b%4=2) (h : Visita n b) : Visita n (2*b+1) := by
  obtain ⟨i,p⟩ := h
  match i with
  | 0 =>
    change Previa n b at p
    unfold Previa at p
    refine ⟨1,Or.inr ?_⟩
    change T (2*b+1)=108*n+80
    exact Salidas.paso _ (by omega)
  | 1 =>
    have u : T b%2=0 := par p
    rw [Salidas.paso (x:=b) (b/2) (by omega)] at u
    omega
  | i+2 =>
    have e : T (T (T (2*b+1)))=T (T b) := by
      rw [Salidas.paso (x:=2*b+1) (3*b+2) (by omega),
        Salidas.paso (x:=3*b+2) ((3*b+2)/2) (by omega),
        Salidas.paso (x:=b) (b/2) (by omega)]
      unfold T; split <;> split <;> omega
    refine ⟨i+3,?_⟩
    rw [abrir,abrir,abrir,e]
    rw [abrir,abrir] at p
    exact p

theorem vertical (f : FinImpar b F) (m : F%4=3) (h : Visita n b) : Visita n (2*b+1) := by
  obtain ⟨i,p⟩ := h
  induction i generalizing b with
  | zero =>
    have u : b%2=0 := par p
    have e : FinImpar b (b+1) := ⟨0,b+1,by simp,by omega,by simp⟩
    have := unico f e
    exact verticalPar (by omega) ⟨0,p⟩
  | succ i ih =>
    by_cases u : b%2=1
    · rw [abrir] at p
      have q := ih (finSiguiente u f) p
      rw [show 2*T b+1=T (2*b+1) by unfold T; split <;> split <;> omega] at q
      exact seguir q
    have e : FinImpar b (b+1) := ⟨0,b+1,by simp,by omega,by simp⟩
    have := unico f e
    exact verticalPar (by omega) ⟨i+1,p⟩

theorem paso (g : Baja a b) (h : Visita n b) : Visita n a := by
  rcases g with ⟨h1,h2⟩|⟨_,h1,h2⟩|⟨h1,h2⟩|⟨_,h1,h2,v⟩
  · exact seguir ((show b=T a by exact (Salidas.paso _ (by omega)).symm) ▸ h)
  · have q : T a=2*b := Salidas.paso _ (by omega)
    have w : T (T a)=b := Salidas.paso _ (by omega)
    exact seguir (seguir (w.symm ▸ h))
  · obtain ⟨i,p⟩ := h
    cases i with
    | zero =>
      have u : b%2=0 := par p
      omega
    | succ i =>
      rw [abrir,Salidas.paso (x:=b) a (by omega)] at p
      exact ⟨i,p⟩
  have eq : a=2*b+1 := by omega
  subst a
  obtain ⟨F,p,m⟩ := mitad.mp v
  exact vertical p m h

theorem ruta (q : Ruta a b) (h : Visita n b) : Visita n a := by
  obtain ⟨i,r⟩ := q
  induction r with
  | fin => exact h
  | paso p _ ih => exact paso p (ih h)

theorem hoja (p : Fuente n s) (q : Hoja a s) : Visita n a := by
  obtain ⟨d,_,r⟩ := fecha p
  apply ruta q.1
  refine ⟨d+1+1,Or.inl ?_⟩
  rw [sumar _ 1,r]
  exact Salidas.paso _ (by omega)

end VisitaFuente
#print axioms VisitaFuente.paso
#print axioms VisitaFuente.hoja
