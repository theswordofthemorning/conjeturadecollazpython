/- Las opciones para dos bloques sucesivos se multiplican
   incluso si las del segundo dependen del valor tras el primero. -/
import MargenesCaida
namespace ProductoPalabras
open Salidas PalabrasExcursion TrasladoSufijo
variable {k l h n : Nat} {P Q R : Nat → Prop}

def Bloque (h k : Nat) (P : Nat → Prop) := ∀ a b : Nat, b%2=1 →
  Muchos k (fun i => i<2^h ∧ P (a+b*i))

def Estable (h : Nat) (P : Nat → Prop) :=
  ∀ x u, P x → P (x+2^h*u)

theorem olvida (p : Bloque h k P) (r : ∀ x, P x → Q x) : Bloque h k Q := by
  intro a b g
  exact imagen (f:=id) (p a b g) (fun _ e => ⟨e.1,r _ e.2⟩) (fun _ _ _ _ e => e)

theorem juntar (p : Bloque h k P) (q : Bloque h l Q) (d : ∀ x, P x → Q x → False)
    (r : ∀ x, P x ∨ Q x → R x) : Bloque h (k+l) R := by
  intro a b g
  have u := unir (p a b g) (q a b g) (fun _ x y => d _ x.2 y.2)
  refine imagen (f:=id) u ?_ (fun _ _ _ _ e => e)
  rintro i (e|e)
  · exact ⟨e.1,r _ (.inl e.2)⟩
  exact ⟨e.1,r _ (.inr e.2)⟩

theorem fibras {f : Nat → Nat} {C : Nat → Nat → Prop}
    (a : ∀ i, i<k → Muchos l (C (f i)))
    (d : ∀ i j x, i<k → j<k → C (f i) x → C (f j) x → i=j) :
    Muchos (k*l) (fun x => ∃ i, i<k ∧ C (f i) x) := by
  induction k with
  | zero => rw [Nat.zero_mul]; exact ninguno _
  | succ k ih =>
    have u := ih (fun i b => a i (by omega)) (fun i j x b c => d i j x (by omega) (by omega))
    have e (x : Nat) (g : ∃ i, i<k ∧ C (f i) x) (t : C (f k) x) : False := by
      obtain ⟨i,b,s⟩ := g
      have := d i k x (by omega) (by omega) s t
      omega
    rw [Nat.succ_mul]
    refine imagen (f:=id) (unir u (a k (by omega)) e) ?_ (fun _ _ _ _ z => z)
    rintro x (⟨i,b,s⟩|s)
    · exact ⟨i,by omega,s⟩
    exact ⟨k,by omega,s⟩

theorem producto (p : Bloque h k P) (e : Estable h P) (q : Bloque n l Q)
    (r : ∀ x, P x → Q (iterar h x) → R x) : Bloque (h+n) (k*l) R := by
  intro a b g
  obtain ⟨f,s,d⟩ := p a b g
  let C (u x : Nat) := x%2^h=u ∧ x<2^(h+n) ∧ R (a+b*x)
  have t (i : Nat) (m : i<k) : Muchos l (C (f i)) := by
    let y := a+b*f i
    let B := 3^(cuenta h y)*b
    have z : B%2=1 := by unfold B; rw [Nat.mul_mod,SufijoDiadico.impar,g]
    have u := q (iterar h y) B z
    refine imagen (f:=fun j => f i+2^h*j) u ?_ ?_
    · rintro j ⟨v,w⟩
      have c := (s i m).1
      refine ⟨by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt c],?_,?_⟩
      · have l := Nat.mul_le_mul_left (2^h) v
        rw [Nat.mul_succ] at l
        rw [Nat.pow_add]
        omega
      rw [Nat.mul_add,← Nat.add_assoc,Nat.mul_left_comm b]
      apply r _ (e _ _ (s i m).2)
      rw [(trasladar _ _ _).2]
      unfold B at w
      rw [Nat.mul_assoc] at w
      exact w
    intro j l _ _ w
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) (Nat.add_left_cancel w)
  have w := fibras t (fun i j x b c u v => d i j b c (u.1.symm.trans v.1))
  refine imagen (f:=id) w ?_ (fun _ _ _ _ z => z)
  rintro x ⟨i,_,v⟩
  exact v.2

theorem peso (n w : Nat) : Bloque n (BinomioExcursion.elegir n w) (fun x => cuenta n x=w) :=
  fun a b g => realiza a b n w g

theorem letra {w : Nat} (u : w≤1) : Bloque 1 1 (fun x => x%2=w) := by
  have z : BinomioExcursion.elegir 1 w=1 := by
    rcases (show w=0 ∨ w=1 by omega) with rfl|rfl <;> rfl
  have t := peso 1 w
  rw [z] at t
  exact olvida t (by simp [cuenta])

theorem fija (w : Nat) : Estable 1 (fun x => x%2=w) := by
  intro x u t
  change (x+2*u)%2=w
  omega

end ProductoPalabras
#print axioms ProductoPalabras.fibras
#print axioms ProductoPalabras.producto
#print axioms ProductoPalabras.letra
