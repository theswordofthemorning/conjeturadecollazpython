/- Producto de las correcciones aditivas de un tramo sin
   repeticiones. Todos los cálculos son enteros. -/
import LongitudAcotada
namespace ProductoOrbita
open Salidas PalabrasExcursion LongitudAcotada
variable {f g : Nat → Nat} {n l x N : Nat}

def prod (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => prod f n*f n

theorem iguales (h : ∀ i, i<n → f i=g i) : prod f n=prod g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prod,prod,ih (fun i t => h i (by omega)),h n (by omega)]

theorem constante (n : Nat) : prod (fun _ => 1) n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prod,ih]

theorem multiplicar (f g : Nat → Nat) (n : Nat) :
    prod (fun i => f i*g i) n=prod f n*prod g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prod,prod,prod,ih]; ac_rfl

def parte (f : Nat → Nat) (N b i : Nat) := if f i<N then f i+b else 1

theorem unico (b : Nat) (h : ∀ i j, i<j → j<n → f i≠f j)
    (v : ∃ i, i<n ∧ f i=N) : prod (fun i => if f i=N then b else 1) n=b := by
  induction n with
  | zero => obtain ⟨i,t,_⟩ := v; omega
  | succ n ih =>
    rw [prod]
    by_cases a : f n=N
    · have e : prod (fun i => if f i=N then b else 1) n=prod (fun _ => 1) n :=
        iguales fun i t => if_neg (fun y => h i n t (by omega) (y.trans a.symm))
      rw [if_pos a,e,constante,Nat.one_mul]
    obtain ⟨i,j,y⟩ := v
    have r : i≠n := fun p => a (by rwa [← p])
    rw [if_neg a,ih (fun i j b c => h i j b (by omega)) ⟨i,by omega,y⟩,Nat.mul_one]

theorem paso (b : Nat) (h : ∀ i j, i<j → j<n → f i≠f j)
    (v : ∃ i, i<n ∧ f i=N) :
    prod (parte f (N+1) b) n=prod (parte f N b) n*(N+b) := by
  have t : prod (parte f (N+1) b) n=
      prod (fun i => parte f N b i*(if f i=N then N+b else 1)) n := by
    apply iguales
    intro i _
    unfold parte
    by_cases y : f i=N
    · simp [y]
    rw [if_neg y,Nat.mul_one]
    split <;> split <;> omega
  rw [t,multiplicar,unico _ h v]

theorem parcial (a : ∀ i, i<n → 0<f i) (h : ∀ i j, i<j → j<n → f i≠f j)
    (q : 0<N) : prod (parte f N 1) n≤N*prod (parte f N 0) n := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases v : ∃ i, i<n ∧ f i=N
    · have g : 0<N := by obtain ⟨i,u,rfl⟩ := v; exact a i u
      rw [paso 1 h v,paso 0 h v,Nat.add_zero]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (ih g)) (Nat.le_of_eq (by ac_rfl))
    have t (b : Nat) : prod (parte f (N+1) b) n=prod (parte f N b) n := by
      apply iguales
      intro i u
      have e : f i≠N := fun y => v ⟨i,u,y⟩
      unfold parte
      split <;> split <;> omega
    rw [t 1,t 0]
    cases N with
    | zero =>
      have g (b : Nat) : prod (parte f 0 b) n=1 := by
        rw [← constante n]; apply iguales; intro i _; unfold parte; simp
      rw [g,g]; decide
    | succ N => exact Nat.le_trans (ih (by omega)) (Nat.mul_le_mul_right _ (by omega))

theorem telescopio (a : ∀ i, i<n → 0<f i) (h : ∀ i j, i<j → j<n → f i≠f j)
    (q : 0<N) (b : ∀ i, i<n → f i<N) :
    prod (fun i => f i+1) n≤N*prod f n := by
  have t (d : Nat) : prod (parte f N d) n=prod (fun i => f i+d) n :=
    iguales fun i u => if_pos (b i u)
  have y := parcial a h q
  rw [t 1,t 0] at y
  exact y

end ProductoOrbita
#print axioms ProductoOrbita.telescopio
