/- De la cota agregada a una familia grande con caída antes de un plazo. -/
import TiempoTecho
import TodoTecho
namespace PlazoTecho
open Salidas FuenteTerminal TechoTerminal MinimosTecho TiempoTecho PalabrasExcursion
open OrigenExcursion BinomioExcursion ExcursionFinita

variable {k b l w h M N m t n : Nat} {p q : Nat → Prop}

theorem repartir (p q : Nat → Prop) (u : Muchos (k+b) p) :
    Muchos k (fun x => p x ∧ q x) ∨ Muchos b (fun x => p x ∧ ¬q x) := by
  induction b generalizing p with
  | zero => exact Or.inr (ninguno _)
  | succ b ih =>
    by_cases a : ∃ x, p x ∧ ¬q x
    · obtain ⟨x,g,f⟩ := a
      have y := RetornoExcursion.borrar (k:=k+b) u x
      rcases ih _ y with v|v
      · left
        exact imagen (f:=id) v (fun _ h => ⟨h.1.1,h.2⟩) (fun _ _ _ _ e => e)
      right
      have r : Muchos 1 (fun z => z=x) :=
        ⟨fun _ => x,fun _ _ => rfl,fun _ _ e d _ => by omega⟩
      have j := PalabrasExcursion.unir v r (fun _ d e => d.1.2 e)
      refine imagen (f:=id) j ?_ (fun _ _ _ _ e => e)
      rintro z (⟨⟨d,_⟩,e⟩|rfl)
      · exact ⟨d,e⟩
      exact ⟨g,f⟩
    left
    refine imagen (f:=id) (RetornoExcursion.recortar u (by omega : k≤k+(b+1))) ?_
      (fun _ _ _ _ e => e)
    intro x d
    refine ⟨d,?_⟩
    apply Classical.byContradiction
    exact fun z => a ⟨x,d,z⟩

def Promesa (M N l m : Nat) :=
  m≤N ∧ Minimo M m ∧ ∃ n s, Fuente n s ∧ M<24*n+17 ∧ Red M s m ∧ iterar l (27*n+20)<m

def Rapida (M N t m : Nat) := m≤N ∧ Minimo M m ∧ ∃ j, j<t ∧ iterar j m<m

theorem lenta (p : Promesa M N l m) (v : ¬Rapida M N (h+l) m) :
    Muchos h (Reserva M m) := by
  obtain ⟨d,g,n,s,f,u,y,c⟩ := p
  apply ocupa g y f u y
  intro i a e
  apply v
  exact ⟨d,g,i+l,by omega,by rw [sumar,e]; exact c⟩

theorem plazo (p : Muchos (k+b) (Promesa M N l)) (v : 3*M+2<b*h) :
    Muchos k (Rapida M N (h+l)) := by
  rcases repartir _ (Rapida M N (h+l)) p with y|y
  · exact imagen (f:=id) y (fun _ d => d.2) (fun _ _ _ _ e => e)
  have z : Muchos b (fun m => Muchos h (Reserva M m)) :=
    imagen (f:=id) y (fun _ a => lenta a.1 a.2) (fun _ _ _ _ e => e)
  have := pocos z
  omega

theorem punto (f : Fuente n (fuente k l b)) :
    27*n+20=base k l+OrigenExcursion.paso k*b := by
  have e := TerminalesHuella.unico (valorF k l b) (valor f).1
  rw [Nat.mul_add,Nat.mul_left_comm (3^(r k)) 12,Nat.mul_add] at e
  unfold base OrigenExcursion.paso
  rw [Nat.mul_assoc,Nat.mul_assoc 9 _ b]
  omega

theorem promesas (u : b+cota k w≤elegir l w) :
    Muchos b (Promesa (alto k l) (limite k l) l) := by
  obtain ⟨e,v,a⟩ := inyeccion (tope k l)
  have d := realiza (base k l) (OrigenExcursion.paso k) l w (impar k)
  have p : Muchos (elegir l w) (fun m => m≤limite k l ∧ Minimo (alto k l) m ∧
      ∃ n s, Fuente n s ∧ alto k l<24*n+17 ∧ Red (alto k l) s m ∧ iterar l (27*n+20)<cota k w) := by
    apply imagen (f:=fun i => e (fuente k l i)) d
    · rintro i ⟨g,h⟩
      have y := acotada g k
      obtain ⟨q,b,r,_⟩ := v _ y (supera k l i)
      obtain ⟨n,f,z⟩ := supera k l i
      refine ⟨Nat.le_trans b y,r,n,_,f,z,q,?_⟩
      rw [punto f]
      exact RetornoExcursion.cota (bajo g k) h
    rintro i j ⟨g,_⟩ ⟨h,_⟩ y
    exact OrigenExcursion.distintos (a _ _ (acotada g k) (acotada h k)
      (supera k l i) (supera k l j) y)
  have q := RetornoExcursion.quitar (RetornoExcursion.recortar p u)
  refine imagen (f:=id) q ?_ (fun _ _ _ _ e => e)
  rintro m ⟨⟨g,h,n,s,f,y,d,w⟩,z⟩
  exact ⟨g,h,n,s,f,y,d,Nat.lt_of_lt_of_le w z⟩

end PlazoTecho
#print axioms PlazoTecho.repartir
#print axioms PlazoTecho.plazo
#print axioms PlazoTecho.promesas
