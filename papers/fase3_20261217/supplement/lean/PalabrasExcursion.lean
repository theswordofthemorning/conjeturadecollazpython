/- En una progresión de paso impar se realizan al menos C(l,w)
   parámetros distintos con w entradas impares durante l pasos. -/
import BinomioExcursion
import VisitaTerminal
namespace PalabrasExcursion
open Salidas BinomioExcursion

def Muchos (k : Nat) (p : Nat → Prop) :=
  ∃ f : Nat → Nat, (∀ i, i<k → p (f i)) ∧
    ∀ i j, i<k → j<k → f i=f j → i=j

def cuenta : Nat → Nat → Nat
  | 0,_ => 0
  | l+1,x => cuenta l (T x)+x%2

def Clase (a q l w u : Nat) := u<2^l ∧ cuenta l (a+q*u)=w

variable {l w k h a q x : Nat} {p b : Nat → Prop}

theorem ninguno (p : Nat → Prop) : Muchos 0 p :=
  ⟨id,fun _ y => by omega,fun _ _ _ _ e => e⟩

theorem unir (u : Muchos k p) (v : Muchos h b) (d : ∀ x, p x → b x → False) :
    Muchos (k+h) (fun x => p x ∨ b x) := by
  obtain ⟨f,c,i⟩ := u
  obtain ⟨g,l,j⟩ := v
  refine ⟨fun x => if x<k then f x else g (x-k),?_,?_⟩
  · intro x y
    dsimp only
    split
    · exact Or.inl (c _ (by omega))
    exact Or.inr (l _ (by omega))
  intro r s y z e
  dsimp only at e
  split at e <;> split at e
  · exact i _ _ (by omega) (by omega) e
  · exact False.elim (d _ (c r (by omega)) (e.symm ▸ l (s-k) (by omega)))
  · exact False.elim (d _ (c s (by omega)) (e ▸ l (r-k) (by omega)))
  have := j _ _ (by omega) (by omega) e
  omega

theorem imagen {f : Nat → Nat} (u : Muchos k p)
    (g : ∀ x, p x → b (f x)) (a : ∀ x y, p x → p y → f x=f y → x=y) : Muchos k b := by
  obtain ⟨j,r,i⟩ := u
  exact ⟨fun x => f (j x),fun x t => g _ (r x t),
    fun x y m n e => i _ _ m n (a _ _ (r x m) (r y n) e)⟩

theorem hijos (g : q%2=1) : ∃ e o, e≤1 ∧ o≤1 ∧ (a+q*e)%2=0 ∧ (a+q*o)%2=1 := by
  by_cases y : a%2=0
  · exact ⟨0,1,by decide,by decide,by omega,by omega⟩
  exact ⟨1,0,by decide,by decide,by omega,by omega⟩

theorem ascenso {d u : Nat} (_r : d≤1) :
    a+q*(2*u+d)=a+q*d+2*(q*u) := by
  rw [Nat.mul_add,Nat.mul_left_comm q 2]; omega

theorem pares {d : Nat} (o : d≤1) (e : (a+q*d)%2=0)
    (h : Muchos k (Clase (T (a+q*d)) q l w)) :
    Muchos k (fun u => Clase a q (l+1) w u ∧ (a+q*u)%2=0) := by
  apply imagen (f:=fun u => 2*u+d) h
  · rintro u ⟨b,c⟩
    have z := ascenso (a:=a) (q:=q) (u:=u) o
    have p : (a+q*(2*u+d))%2=0 := by omega
    refine ⟨⟨by rw [Nat.pow_succ]; omega,?_⟩,p⟩
    rw [cuenta,p,show T (a+q*(2*u+d))=T (a+q*d)+q*u by unfold T; split <;> omega]
    exact c
  intros; omega

theorem impares {d : Nat} (o : d≤1) (e : (a+q*d)%2=1)
    (h : Muchos k (Clase (T (a+q*d)) (3*q) l w)) :
    Muchos k (fun u => Clase a q (l+1) (w+1) u ∧ (a+q*u)%2=1) := by
  apply imagen (f:=fun u => 2*u+d) h
  · rintro u ⟨b,c⟩
    have z := ascenso (a:=a) (q:=q) (u:=u) o
    have p : (a+q*(2*u+d))%2=1 := by omega
    refine ⟨⟨by rw [Nat.pow_succ]; omega,?_⟩,p⟩
    rw [cuenta,p,show T (a+q*(2*u+d))=T (a+q*d)+3*q*u by
      rw [Nat.mul_assoc]; unfold T; split <;> split <;> omega,c]
  intros; omega

theorem realiza (a q l w : Nat) (g : q%2=1) : Muchos (elegir l w) (Clase a q l w) := by
  induction l generalizing a q w with
  | zero =>
    cases w with
    | zero => exact ⟨fun _ => 0,fun _ _ => ⟨by exact Nat.zero_lt_one,rfl⟩,by simp [elegir]⟩
    | succ w => exact ninguno _
  | succ l ih =>
    obtain ⟨e,o,u,v,y,z⟩ := hijos (a:=a) g
    have r := pares u y (ih _ _ w g)
    cases w with
    | zero =>
      rw [cero] at r ⊢
      exact imagen (f:=id) r (fun _ h => h.1) (fun _ _ _ _ h => h)
    | succ w =>
      have j := impares v z (ih _ _ w (by omega))
      have t := unir j r (fun _ h k => by have := h.2; have := k.2; omega)
      exact imagen (f:=id) t (fun _ h => h.elim And.left And.left) (fun _ _ _ _ h => h)

end PalabrasExcursion
#print axioms PalabrasExcursion.realiza
