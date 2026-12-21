import Rastros

/- Estado de dos trayectorias de T. La ecuación se conserva a ambos lados
   de cada transición que se utiliza. No se hace ninguna hipótesis de
   independencia entre las paridades de las dos trayectorias. -/
namespace EnlacePar
open Salidas Letras

structure Dato where
  p : ℤ
  q : ℤ
  d : ℤ
  par : ℕ
  impar : ℕ

def cumple (s : Dato) (x y : ℕ) := s.q * (y:ℤ) = s.p * x + s.d
def otro (s : Dato) (i : ℤ) := (i+s.d)%2
def factor (i : ℤ) := 1 + 2*i

def verifica (s t : Dato) (i : ℤ) : Bool :=
  let b := otro s i
  decide (s.q%2=1 ∧ s.p%2=1 ∧
    t.q * factor b * s.p = s.q * t.p * factor i ∧
    t.q * (factor b * s.d + s.q*b) = s.q * (t.p*i+2*t.d))

theorem numero (x : ℕ) : ((Letras.bit x).toNat:ℤ) = (x:ℤ)%2 := by
  rcases Nat.mod_two_eq_zero_or_one x with e|e <;> simp [Letras.bit,e] <;> omega

theorem paso_entero (x : ℕ) :
    2 * (T x:ℤ) = factor ((x:ℤ)%2) * x + (x:ℤ)%2 := by
  rcases Nat.mod_two_eq_zero_or_one x with e|e
  · rw [show (x:ℤ)%2=0 by omega]
    simp [factor,T,e]
    omega
  · rw [show (x:ℤ)%2=1 by omega]
    norm_num [factor,T,e]
    omega

theorem conserva {s t : Dato} {x y : ℕ} (h : cumple s x y)
    (v : verifica s t (Letras.bit x).toNat = true) :
    cumple t (T x) (T y) := by
  rw [numero] at v
  simp only [verifica,decide_eq_true_eq] at v
  obtain ⟨q,p,e,r⟩ := v
  have l : (y:ℤ)%2 = otro s ((x:ℤ)%2) := by
    have a := congrArg (fun z : ℤ => z%2) h
    change s.q*(y:ℤ)%2=(s.p*x+s.d)%2 at a
    rw [Int.mul_emod,Int.add_emod,Int.mul_emod s.p,q,p] at a
    unfold otro
    omega
  rw [←l] at e r
  have nz : 2*s.q ≠ 0 := by omega
  unfold cumple at h ⊢
  apply mul_left_cancel₀ nz
  linear_combination s.q*t.q * (paso_entero y) - s.q*t.p * (paso_entero x)
    + t.q*factor ((y:ℤ)%2) * h + (x:ℤ)*e + r

#print axioms conserva
end EnlacePar
