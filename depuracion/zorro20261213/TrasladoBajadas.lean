/- Una mezcla finita de bajadas y pasos de T se lleva a un
   prefijo ordinario de la misma órbita seguido de una ruta decreciente. -/
import RelojFuente
namespace TrasladoBajadas
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal InversaHuellas
variable {a b s t n i j F : Nat}

theorem finSiguiente (r : b%2=1) (f : FinImpar b F) : FinImpar (T b) F := by
  obtain ⟨k,u,e,o,h⟩ := f
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.pow_succ',Nat.mul_assoc] at e h
    refine ⟨k,3*u,?_,by omega,?_⟩
    · rw [Nat.mul_left_comm]; unfold T; split <;> omega
    rw [Nat.mul_left_comm]; exact h

theorem vertical (p : 0<b) (h : ∃ F, FinImpar b F ∧ F%4=3) (i : Nat) :
    ∃ j, j≤i+1 ∧ Ruta (iterar j (2*b+1)) (iterar i b) := by
  induction i generalizing b with
  | zero =>
    exact ⟨0,by omega,uno (a:=2*b+1) (b:=b) (Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega,mitad.mpr h⟩)))⟩
  | succ i ih =>
    obtain ⟨F,f,u⟩ := h
    by_cases q : b%2=1
    · obtain ⟨j,k,w⟩ := ih (b:=T b) (positivo p 1) ⟨F,finSiguiente q f,u⟩
      refine ⟨j+1,by omega,?_⟩
      rw [abrir,abrir,show T (2*b+1)=2*T b+1 by unfold T; split <;> split <;> omega]
      exact w
    have v : b%4=2 := by
      have e : FinImpar b (b+1) := ⟨0,b+1,by simp,by omega,by simp⟩
      have := unico f e
      omega
    cases i with
    | zero =>
      have l : Baja (2*b+1) b :=
        Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega,mitad.mpr ⟨_,f,u⟩⟩))
      have d : Baja b (T b) := Or.inl ⟨by omega,by unfold T; split <;> omega⟩
      exact ⟨0,by omega,unir (uno l) (uno d)⟩
    | succ i =>
      have e : T (T (T (2*b+1)))=T (T b) := by
        rw [Salidas.paso (x:=2*b+1) (3*b+2) (by omega),
          Salidas.paso (x:=3*b+2) ((3*b+2)/2) (by omega),
          Salidas.paso (x:=b) (b/2) (by omega)]
        unfold T; split <;> split <;> omega
      refine ⟨i+3,by omega,?_⟩
      rw [abrir,abrir,abrir,abrir,abrir,e]
      exact mismo _

theorem simple (g : 0<a) (l : Baja a b) (i : Nat) :
    ∃ j, j≤i+2 ∧ Ruta (iterar j a) (iterar i b) := by
  rcases l with ⟨h,f⟩|⟨_,h,f⟩|⟨h,f⟩|⟨_,h,f,v⟩
  · refine ⟨i+1,by omega,?_⟩
    rw [abrir,Salidas.paso (x:=a) b (by omega)]
    exact mismo _
  · refine ⟨i+2,by omega,?_⟩
    rw [abrir,abrir,Salidas.paso (x:=a) (2*b) (by omega),Salidas.paso (x:=2*b) b (by omega)]
    exact mismo _
  · cases i with
    | zero => exact ⟨0,by omega,uno (Or.inr (Or.inr (Or.inl ⟨h,f⟩)))⟩
    | succ i =>
      refine ⟨i,by omega,?_⟩
      rw [abrir,Salidas.paso (x:=b) a (by omega)]
      exact mismo _
  have eq : a=2*b+1 := by omega
  have l : 0<b := by omega
  subst a
  obtain ⟨j,d,w⟩ := vertical l (mitad.mp v) i
  exact ⟨j,by omega,w⟩

theorem camino (g : 0<a) (l : Camino a n b) (i : Nat) :
    ∃ j, j≤i+2*n ∧ Ruta (iterar j a) (iterar i b) := by
  induction l with
  | fin => exact ⟨i,by omega,mismo _⟩
  | paso f _ ih =>
    obtain ⟨j,k,w⟩ := ih (menor g f).1
    obtain ⟨u,v,z⟩ := simple g f j
    exact ⟨u,by omega,unir z w⟩

def Alcanza (a b : Nat) := ∃ i, Ruta (iterar i a) b

theorem trans (g : 0<a) (u : Alcanza a b) (v : Alcanza b s) : Alcanza a s := by
  obtain ⟨i,n,l⟩ := u
  obtain ⟨j,h⟩ := v
  obtain ⟨k,_,q⟩ := camino (positivo g i) l j
  exact ⟨i+k,by rw [sumar]; exact unir q h⟩

theorem fecha (p : Fuente n s) : ∃ d, RelojFuente.Reloj s n d ∧ iterar (d+1) s=24*n+17 := by
  obtain ⟨d,v,h,o,e⟩ := RelojFuente.reloj p
  have z : s+1=2^(d+1)*(2*v) := by rw [← Nat.mul_assoc,← Nat.pow_succ]; exact h
  have u := Triangulo.racha _ _ _ z
  refine ⟨d,⟨v,h,o,e⟩,?_⟩
  rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm] at e
  rw [Nat.mul_left_comm] at u
  omega

end TrasladoBajadas
#print axioms TrasladoBajadas.camino
#print axioms TrasladoBajadas.trans
#print axioms TrasladoBajadas.fecha
