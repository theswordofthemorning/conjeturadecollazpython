/- Etiquetas para los pasos anteriores a la visita común.
   Se permite el índice i si i=0 o 2^(i-1) divide al sucesor de a. -/
import VisitaTerminal
namespace TramoTecho
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal PesoFlechas TechoTerminal
open MinimosTecho

def Ficha (M s z : Nat) :=
  ∃ a i, Red M s a ∧ 2^(i-1) ∣ a+1 ∧ iterar i a=z

def Tramo (M s x z : Nat) :=
  ∃ j, iterar j x=z ∧ ∀ i, i<j → Ficha M s (iterar i x)

def Cola (M s x z : Nat) :=
  ∃ F, FinImpar x F ∧ Tramo M s (T (T (F-1))) z

variable {M s x y z a b F i j n : Nat} {p q : Punto}

theorem unir (a : Tramo M s x y) (b : Tramo M s y z) : Tramo M s x z := by
  obtain ⟨m,rfl,u⟩ := a
  obtain ⟨l,h,v⟩ := b
  refine ⟨m+l,by rw [sumar]; exact h,?_⟩
  intro i e
  rcases Nat.lt_or_ge i m with t|t
  · exact u i t
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le t
  rw [sumar]
  exact v k (by omega)

theorem despues (p : Red M s x) (h : FinImpar x F) :
    Tramo M s (T x) (T (T (F-1))) := by
  obtain ⟨r,v,u,_,rfl⟩ := h
  have b := Triangulo.racha _ _ _ u
  refine ⟨r+1,?_,?_⟩
  · change iterar (r+1) (iterar 1 x)=_
    rw [← sumar,show 1+(r+1)=r+2 by omega,sumar r 2,show 3^r*v-1=iterar r x by omega]
    rfl
  intro i k
  refine ⟨x,1+i,p,?_,by rw [sumar]; rfl⟩
  obtain ⟨l,q⟩ := Nat.exists_eq_add_of_le (show i≤r by omega)
  rw [show 1+i-1=i by omega,u,q,Nat.pow_add,Nat.mul_assoc]
  exact Nat.dvd_mul_right _ _

theorem desde (p : Red M s x) (h : Cola M s x z) : Tramo M s (T x) z := by
  obtain ⟨_,g,y⟩ := h
  exact unir (despues p g) y

theorem inicio (p : Red M s x) (h : Cola M s x z) : Tramo M s x z := by
  refine unir (y:=T x) ⟨1,rfl,?_⟩ (desde p h)
  intro i k
  exact ⟨x,i,p,by rw [show i-1=0 by omega,Nat.pow_zero]; exact Nat.one_dvd _,rfl⟩

theorem baja (p : Red M s a) (h : Baja a b) : Red M s b := by
  have q := (limites p).2.2
  exact .unir p (.baja q.1 q.2 h)

theorem padre (p : Red M s a) (u : Baja a b) (h : Cola M s b z) : Cola M s a z := by
  have w := desde (baja p u) h
  rcases u with ⟨e,rfl⟩|⟨_,d,e⟩|⟨_,d⟩|⟨_,o,rfl,f⟩
  · exact ⟨a+1,⟨0,a+1,by simp,by omega,by simp⟩,by
      rw [Nat.add_sub_cancel,show T a=a/2 by unfold T; rw [if_pos e]]; exact w⟩
  · exact ⟨3*((a+1)/2),⟨1,(a+1)/2,by omega,by omega,rfl⟩,by
      rw [show T (3*((a+1)/2)-1)=b by unfold T; split <;> omega]; exact w⟩
  · obtain ⟨G,g,_⟩ := existe a
    obtain ⟨B,q,v⟩ := h
    have y := unico q (conservar g d)
    exact ⟨G,g,by rwa [y] at v⟩
  rw [show a=2*(a/2)+1 by omega] at f
  obtain ⟨G,g,k⟩ := InversaHuellas.mitad.mp f
  obtain ⟨B,q,v⟩ := h
  have y := unico q g
  rw [y] at v
  have t : FinImpar a (3*G) := by
    obtain ⟨r,u,e,m,rfl⟩ := g
    exact ⟨r+1,u,by rw [Nat.pow_succ',Nat.mul_assoc]; omega,m,
      by rw [Nat.pow_succ',Nat.mul_assoc]⟩
  refine ⟨3*G,t,?_⟩
  rw [show T (T (3*G-1))=T (T (G-1)) by unfold T; repeat' first | omega | split]
  exact v

theorem ruta (p : Red M s a) (r : Ruta a b) :
    Red M s b ∧ (Cola M s b z → Cola M s a z) := by
  obtain ⟨_,v⟩ := r
  induction v with
  | fin => exact ⟨p,id⟩
  | paso h _ ih =>
    obtain ⟨t,m⟩ := ih (baja p h)
    exact ⟨t,fun g => padre p h (m g)⟩

theorem puente (r : Red M s a) (f : Fuente n a) (u : 24*n+17≤M) :
    Red M s (18*n+13) := by
  have h : Red M (24*n+17) (24*n+17) := .base (by omega) u
  have q := (ruta (z:=0) (baja h (ramaR n)) f.1).1
  exact .unir (.unir r (.vuelta q)) (baja h (ramaD n))

theorem lista (h : Avance (· ≤ M) p q) (b : Red M s p.1) :
    Red M s q.1 ∧ (Cola M s q.1 z → Cola M s p.1 z) := by
  induction h with
  | cero => exact ⟨b,id⟩
  | uno => exact ⟨b,id⟩
  | @arco n a i u f =>
    have y := puente b f u
    have l := ruta (z:=z) y (PrioridadR.selector _ (by omega : 0<18*n+13)).1
    refine ⟨l.1,fun v => ⟨_,(valor f).1,?_⟩⟩
    rw [show T (36*n+27-1)=18*n+13 by unfold T; split <;> omega]
    exact desde y (l.2 v)
  | suma _ _ ih ij =>
    obtain ⟨t,k⟩ := ih b
    obtain ⟨a,l⟩ := ij t
    exact ⟨a,fun v => k (l v)⟩

theorem visita (f : Fuente n s) (u : M<24*n+17) (p : Red M s x) :
    Tramo M s x (27*n+20) := by
  have a := (limites p).1
  have c : Cerrada M s := ⟨n,f,u⟩
  obtain ⟨i,j,_,g⟩ := (transporte c p).mp (caracter c a) 0
  have r := ruta (z:=27*n+20) p (PrioridadR.selector _ (limites p).2.2.1).1
  apply inicio p
  apply r.2
  apply (lista g r.1).2
  refine ⟨_,(valor f).1,0,?_,fun _ h => by omega⟩
  change T (T (36*n+27-1))=_
  rw [show T (36*n+27-1)=18*n+13 by unfold T; split <;> omega]
  unfold T
  split <;> omega

end TramoTecho
#print axioms TramoTecho.padre
#print axioms TramoTecho.lista
#print axioms TramoTecho.visita
