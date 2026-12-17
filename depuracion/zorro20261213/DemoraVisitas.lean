/- La tercera visita contando hacia atrás desde K fuerza
   un límite inferior para la primera fecha de salida. -/
import VisitasSalida
namespace VisitasSalida
open Salidas VecinasPrefijo SalidaTerminal TerminalesHuella
open RedHuellas ComponenteTerminal
variable {L H x n i j k m r t K : Nat}

def Encuentro (x n K : Nat) :=
  iterar K x=27*n+20 ∧ ∀ i, i<K → iterar i x≠27*n+20

theorem antes (p : Reduce (iterar m x) n) (q : Encuentro x n K)
    (b : m+1<j) (h : j<K) (w : Marca x j) :
    j=m+4 ∧ ¬Marca x (m+1) ∧ ∃ k, iterar m x=16*k+3 ∧ k%3=2 := by
  obtain ⟨r,_,g,u⟩ := interior p
  rw [← sumar] at g
  have c : K≤m+r := Nat.le_of_not_gt fun e => q.2 _ e g
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show m≤j by omega)
  unfold Marca at *
  rw [sumar] at w
  obtain ⟨d,_,a,v⟩ := u l (by omega) (by omega) w
  rw [sumar m 1]
  exact ⟨by omega,a,v⟩

theorem tercera (p : Reduce (iterar m x) n) (q : Encuentro x n K)
    (b : i<j) (h : j<K) (v : Marca x i) (w : Marca x j) : i≤m := by
  have d := separacion v w b
  by_cases e : m+1<j
  · obtain ⟨g,a,_⟩ := antes p q e h w
    have l : i≠m+1 := fun z => a (z ▸ v)
    omega
  omega

def Lista (x H K : Nat) : Nat → Prop
  | 0 => True
  | b+1 => ∃ i, H+3≤i ∧ i<K ∧ Marca x i ∧ Lista x H i b

theorem espacio {b : Nat} (l : Lista x H K (b+1)) (u : Marca x K) :
    H+3*(b+2)≤K := by
  induction b generalizing K with
  | zero =>
    obtain ⟨i,o,h,v,_⟩ := l
    have := separacion v u h
    omega
  | succ b ih =>
    obtain ⟨i,o,h,v,t⟩ := l
    have := separacion v u h
    have := ih t v
    omega

theorem demora {b : Nat} (p : Reduce (iterar m x) n) (q : Encuentro x n K)
    (l : Lista x H K (b+2)) : H+3*b+4≤m+1 := by
  obtain ⟨j,_,u,w,i,c,h,v,t⟩ := l
  have a := tercera p q h u v w
  cases b with
  | zero => omega
  | succ b =>
    have := espacio t v
    omega

end VisitasSalida
#print axioms VisitasSalida.antes
#print axioms VisitasSalida.tercera
#print axioms VisitasSalida.demora
