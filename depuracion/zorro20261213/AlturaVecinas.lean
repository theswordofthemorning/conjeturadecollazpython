/- Vecinos positivos al mismo reloj. Los pesos cuentan impares ya leídos. -/
import Reinicios
namespace AlturaVecinas
open Salidas Reinicios

def Paso (x u a : Nat) : Prop :=
  (a=0 ∧ x=2*u) ∨ (a=1 ∧ 3*x+1=2*u)

theorem marcha (x : Nat) : Paso x (T x) (x%2) := by
  unfold Paso T
  split <;> omega

def Piso (n x y : Nat) := x < y ∧ (y=x+5 → x<8*n)
def Uno (n x y : Nat) :=
  3*x+4 ≤ y ∧ y%3 ≠ 0 ∧
  (y=3*x+4 → x<2*n) ∧ (y=3*x+7 → 3*x+2<8*n) ∧ (y=3*x+8 → x<4*n)
def Dos (n x y : Nat) :=
  9*x+8 ≤ y ∧ y%3 = 2 ∧ (y=9*x+11 → 3*x+1<4*n)

inductive Orden (n x y p q : Nat) : Prop where
  | piso (eq : p=q) (h : Piso n x y)
  | uno (eq : q=p+1) (h : Uno n x y)
  | dos (eq : q=p+2) (h : Dos n x y)
  | izq (k : Nat) (eq : p=q+k+1) (h : x < 3^(k+1)*y) (unidad : x%3 ≠ 0)

theorem derecha {n x y p q u v a b : Nat}
    (hn : n > 0) (hu : n ≤ u) (hy : y < 16*n+10) (hv : v < 16*n+10)
    (corto : p=q → y=x+1 → x<2*n)
    (i : Paso x u a) (d : Paso y v b)
    (h : Orden n x y p q) : Orden n u v (p+a) (q+b) := by
  cases h with
  | piso eq h =>
    unfold Piso at h
    rcases i with ⟨rfl,i⟩ | ⟨rfl,i⟩ <;> rcases d with ⟨rfl,d⟩ | ⟨rfl,d⟩
    · apply Orden.piso (by omega)
      unfold Piso
      omega
    · apply Orden.uno (by omega)
      unfold Uno
      have := corto eq
      omega
    · apply Orden.izq 0 (by omega) <;> omega
    · apply Orden.piso (by omega)
      unfold Piso
      omega
  | uno eq h =>
    unfold Uno at h
    have un : v%3 ≠ 0 := by
      rcases d with ⟨_,d⟩ | ⟨_,d⟩
      · intro hc
        have : y = 3*(2*(v/3)) := by omega
        exact h.2.1 (by rw [this, Nat.mul_mod_right])
      · omega
    rcases i with ⟨rfl,i⟩ | ⟨rfl,i⟩ <;> rcases d with ⟨rfl,d⟩ | ⟨rfl,d⟩
    · apply Orden.uno (by omega)
      unfold Uno
      omega
    · apply Orden.dos (by omega)
      unfold Dos
      omega
    · apply Orden.piso (by omega)
      unfold Piso
      omega
    · apply Orden.uno (by omega)
      unfold Uno
      omega
  | dos eq h =>
    unfold Dos at h
    rcases i with ⟨rfl,i⟩ | ⟨rfl,i⟩ <;> rcases d with ⟨rfl,d⟩ | ⟨rfl,d⟩
    · omega
    · omega
    · apply Orden.uno (by omega)
      unfold Uno
      omega
    · apply Orden.dos (by omega)
      unfold Dos
      omega
  | izq k eq h unidad =>
    have pos : 0 < 3^(k+1) := Nat.pow_pos (by decide)
    rcases i with ⟨rfl,i⟩ | ⟨rfl,i⟩ <;> rcases d with ⟨rfl,d⟩ | ⟨rfl,d⟩
    · apply Orden.izq k (by omega) _ (by omega)
      rw [d,Nat.mul_left_comm] at h
      omega
    · cases k with
      | zero =>
        apply Orden.piso (by omega)
        unfold Piso
        omega
      | succ j =>
        apply Orden.izq j (by omega) _ (by omega)
        have hd := congrArg (fun z => 3^(j+1)*z) d
        rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm,Nat.mul_left_comm _ 2] at hd
        rw [Nat.pow_succ',Nat.mul_assoc] at h
        omega
    · apply Orden.izq (k+1) (by omega) _ (by omega)
      rw [d,Nat.mul_left_comm] at h
      rw [Nat.pow_succ',Nat.mul_assoc]
      omega
    · apply Orden.izq k (by omega) _ (by omega)
      have hd := congrArg (fun z => 3^(k+1)*z) d
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm,Nat.mul_left_comm _ 2] at hd
      omega

/-- Información adicional si los dos sitios son pequeños, aun pasando por vecinos. -/
def Retornos (n x y p q : Nat) : Prop :=
  (p=q → y=x+1 → x<2*n) ∧
  (p=q → y=x+2 → x<4*n) ∧
  (p=q+1 → x+1=3*y → x<4*n) ∧
  (p=q+1 → x+2=3*y → x<8*n)

theorem apretar {n x y p q u v a b : Nat}
    (hn : n > 0) (hx : x < 8*n+4) (hy : y < 8*n+4)
    (i : Paso x u a) (d : Paso y v b)
    (o : Orden n x y p q) (r : Retornos n x y p q) :
    Retornos n u v (p+a) (q+b) := by
  have iz : p=q+1 → x%3 ≠ 0 := by
    intro eq
    cases o <;> omega
  have iz2 : p=q+2 → x<9*y := by
    intro eq
    cases o with
    | izq k e h _ =>
      have hk : k=1 := by omega
      subst k
      omega
    | _ => omega
  have de : q=p+1 → y%3 ≠ 0 := by
    intro eq
    cases o with
    | uno _ h => exact h.2.1
    | _ => omega
  unfold Retornos at *
  rcases i with ⟨rfl,i⟩ | ⟨rfl,i⟩ <;> rcases d with ⟨rfl,d⟩ | ⟨rfl,d⟩ <;>
    refine ⟨?_,?_,?_,?_⟩ <;> intro e f <;> omega

theorem ultimo (i x : Nat) :
    iterar (i+1) x = T (iterar i x) ∧
    peso (i+1) x = peso i x + iterar i x % 2 := by
  induction i generalizing x with
  | zero => simp [peso,iterar]
  | succ i ih =>
    rw [iterar, peso, (ih (T x)).1, (ih (T x)).2, iterar, peso, Nat.add_assoc]
    exact ⟨rfl, rfl⟩

def Control (n h : Nat) : Prop :=
  ∀ i ≤ h, n ≤ iterar i n ∧ iterar i (n+1) < 16*n+10

def Relevo (n h : Nat) : Prop :=
  ∀ i < h, peso i n = peso i (n+1) →
    iterar i (n+1) = iterar i n + 1 → iterar i n < 2*n

def Pequenos (n h : Nat) : Prop :=
  ∀ i ≤ h, iterar i n < 8*n+4 ∧ iterar i (n+1) < 8*n+4

theorem conserva {n h : Nat} (hn : 0 < n) (c : Control n h)
    (r : Relevo n h ∨ Pequenos n h) :
    Orden n (iterar h n) (iterar h (n+1)) (peso h n) (peso h (n+1)) ∧
    (Pequenos n h → Retornos n (iterar h n) (iterar h (n+1)) (peso h n) (peso h (n+1))) := by
  induction h with
  | zero =>
    simp only [iterar,peso]
    refine ⟨Orden.piso rfl ?_, fun _ => ?_⟩
    · unfold Piso
      omega
    · unfold Retornos
      omega
  | succ h ih =>
    have anterior := ih (fun i hi => c i (by omega)) (by
      cases r with
      | inl t => exact Or.inl (fun i hi => t i (by omega))
      | inr t => exact Or.inr (fun i hi => t i (by omega)))
    have corto : peso h n = peso h (n+1) →
        iterar h (n+1) = iterar h n + 1 → iterar h n < 2*n := by
      cases r with
      | inl t => exact t h (by omega)
      | inr t => exact (anterior.2 (fun i hi => t i (by omega))).1
    have nuevo := c (h+1) (by omega)
    rw [(ultimo h n).1, (ultimo h (n+1)).1] at nuevo
    rw [(ultimo h n).1, (ultimo h (n+1)).1, (ultimo h n).2, (ultimo h (n+1)).2]
    refine ⟨derecha hn nuevo.1 (c h (by omega)).2 nuevo.2 corto (marcha _) (marcha _) anterior.1, ?_⟩
    intro t
    exact apretar hn (t h (by omega)).1 (t h (by omega)).2 (marcha _) (marcha _)
      anterior.1 (anterior.2 (fun i hi => t i (by omega)))

def Fusion (n h : Nat) :=
  peso h n = peso h (n+1) ∧ iterar h n = iterar h (n+1)

theorem separacion {n h : Nat} (hn : 0 < n) (c : Control n h)
    (r : Relevo n h ∨ Pequenos n h) (eq : peso h n = peso h (n+1)) :
    iterar h n < iterar h (n+1) := by
  cases (conserva hn c r).1 with
  | piso _ t => exact t.1
  | _ => omega

theorem dieciseis {n h : Nat} (hn : 0 < n)
    (f : Fusion n h) (b : ∀ i ≤ h, n ≤ iterar i n) (r : Relevo n h) :
    ∃ i ≤ h, 16*n+10 ≤ iterar i (n+1) := by
  apply Classical.byContradiction
  intro t
  have c : Control n h := by
    intro i hi
    exact ⟨b i hi, Nat.lt_of_not_ge (fun hi2 => t ⟨i,hi,hi2⟩)⟩
  exact (Nat.ne_of_lt (separacion hn c (.inl r) f.1)) f.2

theorem ocho {n h : Nat} (hn : 0 < n) (f : Fusion n h)
    (b : ∀ i ≤ h, n ≤ iterar i n) :
    ∃ i ≤ h, 8*n+4 ≤ iterar i n ∨ 8*n+4 ≤ iterar i (n+1) := by
  apply Classical.byContradiction
  intro t
  have r : Pequenos n h := by
    intro i hi
    exact ⟨Nat.lt_of_not_ge (fun hi2 => t ⟨i,hi,.inl hi2⟩),
           Nat.lt_of_not_ge (fun hi2 => t ⟨i,hi,.inr hi2⟩)⟩
  have c : Control n h := by
    intro i hi
    have := (r i hi).2
    exact ⟨b i hi, by omega⟩
  exact (Nat.ne_of_lt (separacion hn c (.inr r) f.1)) f.2

#print axioms separacion
#print axioms dieciseis
#print axioms ocho
end AlturaVecinas
