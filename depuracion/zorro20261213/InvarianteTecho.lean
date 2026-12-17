/- Una componente sin fuente cerrada y ajena al 1 sólo puede
   conducir a un ciclo ordinario. -/
import FronteraTecho
import EtiquetasTecho
import VentanasVisita
namespace InvarianteTecho
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal TechoTerminal MinimosTecho
open TramoTecho FronteraTecho
variable {M m a x y F n i : Nat}

theorem uno (g : Red M m x) : Ficha M m (T x) :=
  ⟨x,1,g,by exact Nat.one_dvd _,rfl⟩

theorem siguienteQ (p : Exceso M m) (h : Red M m a) (f : FinImpar a F) :
    Ficha M m (T (T (F-1))) := by
  induction a using Nat.strongRecOn generalizing F with
  | ind a ih =>
    have g := (limites h).2.2.1
    by_cases t : Terminal a
    · have b := p.1.2.2 _ h
      have c := p.1.1
      obtain ⟨n,u⟩ := corresponde g t (by omega)
      have y : 24*n+17≤M := Nat.le_of_not_lt (fun z => p.2 ⟨a,h,n,u,z⟩)
      rw [unico f (valor u).1,show T (36*n+27-1)=18*n+13 by unfold T; split <;> omega]
      exact uno (puente h u y)
    obtain ⟨b,r⟩ := Classical.byContradiction (fun z : ¬∃ b, Baja a b =>
      t fun b u => z ⟨b,u⟩)
    have v := baja h r
    have l := (menor g r).2.1
    rcases r with ⟨e,rfl⟩|⟨_,d,w⟩|⟨_,d⟩|⟨_,o,rfl,z⟩
    · rw [unico f (show FinImpar a (a+1) from ⟨0,a+1,by simp,by omega,by simp⟩),
          Nat.add_sub_cancel,show T a=a/2 by unfold T; rw [if_pos e]]
      exact uno v
    · rw [unico f (show FinImpar a (3*((a+1)/2)) from ⟨1,(a+1)/2,by omega,by omega,rfl⟩),
          show T (3*((a+1)/2)-1)=b by unfold T; split <;> omega]
      exact uno v
    · exact ih b l v (conservar f d)
    rw [show a=2*(a/2)+1 by omega] at z
    obtain ⟨G,r,w⟩ := InversaHuellas.mitad.mp z
    have u : FinImpar a (3*G) := by
      obtain ⟨k,y,b,o,rfl⟩ := r
      exact ⟨k+1,y,by rw [Nat.pow_succ',Nat.mul_assoc]; omega,o,
        by rw [Nat.pow_succ',Nat.mul_assoc]⟩
    rw [unico f u,show T (T (3*G-1))=T (T (G-1)) by unfold T; repeat' first | omega | split]
    exact ih _ l v r

theorem estable (p : Exceso M m) (h : Ficha M m x) : Ficha M m (T x) := by
  obtain ⟨a,i,g,d,rfl⟩ := h
  by_cases e : 2^i ∣ a+1
  · exact ⟨a,i+1,g,e,by rw [sumar i 1]; rfl⟩
  cases i with
  | zero => exact False.elim (e (Nat.one_dvd _))
  | succ i =>
    obtain ⟨v,u⟩ := (show 2^i ∣ a+1 from d)
    have o : v%2=1 := by
      by_cases w : v%2=0
      · apply False.elim
        apply e
        rw [u,Nat.pow_succ]
        obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero w
        exact ⟨k,(Nat.mul_assoc _ _ _).symm⟩
      omega
    have y := Triangulo.racha _ _ _ u
    rw [sumar i 1,show iterar i a=3^i*v-1 by omega]
    exact siguienteQ p g ⟨i,v,u,o,rfl⟩

theorem todos (p : Exceso M m) (i : Nat) : Ficha M m (iterar i m) := by
  induction i with
  | zero =>
    have a := p.1.1
    exact ⟨m,0,.base (by omega) p.1.2.1,by exact Nat.one_dvd _,rfl⟩
  | succ i ih => rw [sumar i 1]; exact estable p ih

end InvarianteTecho
#print axioms InvarianteTecho.siguienteQ
#print axioms InvarianteTecho.estable
#print axioms InvarianteTecho.todos
