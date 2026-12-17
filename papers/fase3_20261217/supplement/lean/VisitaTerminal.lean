/- Desde x, consumir la primera entrada par y un paso más.
   La cola resultante contiene en orden las colas de todos sus hijos. -/
import MinimosTecho
namespace VisitaTerminal
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal PesoFlechas
open TechoTerminal
variable {a b x y z F n s i j M : Nat} {U : Nat → Prop} {p q : Punto}

def Cola (a z : Nat) :=
  ∃ F j, FinImpar a F ∧ iterar j (T (T (F-1)))=z

theorem desde (h : Cola a z) : ∃ l, iterar l (T a)=z := by
  obtain ⟨_,j,⟨r,v,e,_,rfl⟩,b⟩ := h
  have k := Triangulo.racha _ _ _ e
  have y : iterar (r+2+j) a=z := by
    rw [sumar (r+2),sumar r 2,show iterar r a=3^r*v-1 by omega]
    exact b
  rw [show r+2+j=1+(r+1+j) by omega,sumar 1] at y
  exact ⟨_,y⟩

theorem visita (h : Cola a z) : ∃ l, iterar l a=z := by
  obtain ⟨l,g⟩ := desde h
  exact ⟨1+l,by rw [sumar]; exact g⟩

theorem padre (u : Baja a b) (h : Cola b z) : Cola a z := by
  obtain ⟨l,w⟩ := desde h
  rcases u with ⟨p,rfl⟩|⟨_,d,e⟩|⟨_,d⟩|⟨_,o,rfl,f⟩
  · refine ⟨a+1,l,⟨0,a+1,by simp,by omega,by simp⟩,?_⟩
    rw [Nat.add_sub_cancel,show T a=a/2 by unfold T; rw [if_pos p]]
    exact w
  · refine ⟨3*((a+1)/2),l,⟨1,(a+1)/2,by omega,by omega,rfl⟩,?_⟩
    rw [show T (3*((a+1)/2)-1)=b by unfold T; split <;> omega]
    exact w
  · obtain ⟨G,g,_⟩ := existe a
    obtain ⟨B,j,q,v⟩ := h
    have y := unico q (conservar g d)
    exact ⟨G,j,g,by rwa [y] at v⟩
  rw [show a=2*(a/2)+1 by omega] at f
  obtain ⟨G,g,k⟩ := InversaHuellas.mitad.mp f
  obtain ⟨B,j,q,v⟩ := h
  have y := unico q g
  rw [y] at v
  have p : FinImpar a (3*G) := by
    obtain ⟨r,u,e,m,rfl⟩ := g
    exact ⟨r+1,u,by rw [Nat.pow_succ',Nat.mul_assoc]; omega,m,
      by rw [Nat.pow_succ',Nat.mul_assoc]⟩
  refine ⟨3*G,j,p,?_⟩
  rw [show T (T (3*G-1))=T (T (G-1)) by unfold T; repeat' first | omega | split]
  exact v

theorem anterior (r : Ruta a b) (h : Cola b z) : Cola a z := by
  obtain ⟨_,p⟩ := r
  induction p with
  | fin => exact h
  | paso u _ ih => exact padre u (ih h)

theorem flecha (f : Fuente n s) (h : Cola (PrioridadR.inicial (18*n+13)) z) :
    Cola s z := by
  obtain ⟨l,w⟩ := desde (anterior (PrioridadR.selector _ (by omega : 0<18*n+13)).1 h)
  refine ⟨_,l,(valor f).1,?_⟩
  rw [show T (36*n+27-1)=18*n+13 by unfold T; split <;> omega]
  exact w

theorem lista (b : Avance U p q) (h : Cola q.1 z) : Cola p.1 z := by
  induction b with
  | cero => exact h
  | uno => exact h
  | arco _ _ f => exact flecha f h
  | suma _ _ ih ij => exact ih (ij h)

theorem punto (f : Fuente n s) : Cola s (27*n+20) := by
  refine ⟨_,0,(valor f).1,?_⟩
  change T (T (36*n+27-1))=_
  rw [show T (36*n+27-1)=18*n+13 by unfold T; split <;> omega]
  unfold T
  split <;> omega

theorem comun (f : Fuente n s) (u : M<24*n+17) (p : Red M s x) :
    ∃ j, iterar j x=27*n+20 := by
  have a := (valor f).2
  have c : Cerrada M s := ⟨n,f,u⟩
  obtain ⟨i,j,_,g⟩ := (transporte c p).mp (caracter c (by omega)) 0
  have b := (MinimosTecho.limites p).2.2.1
  have q : Cola (PrioridadR.inicial x) (27*n+20) := lista g (punto f)
  exact visita (anterior (PrioridadR.selector _ b).1 q)

end VisitaTerminal
#print axioms VisitaTerminal.padre
#print axioms VisitaTerminal.flecha
#print axioms VisitaTerminal.lista
#print axioms VisitaTerminal.comun
