import Diccionario
import ValoresRapidos

/-!
  Pesos auxiliares para el exponente cuatro quintos. La salida
  de Python es una candidata. La desigualdad y su alcance se
  comprobarán en el núcleo sobre el periodo entero de cada fila.
-/
namespace Rapidez
open Finset Ratón.Flexible
variable {a b c d e i j k r s t x y z n u v N L H K : ℕ}
local notation "U" => (10000000:ℕ)
local notation "W" => (1000000:ℕ)
local notation "A" => (24082246:ℕ)
local notation "B" => (17411012:ℕ)

def valor (x c : ℕ) := (fila c >>> (20*(x%2187))) &&& 1048575
def hijo (x e : ℕ) := (2^e*x-1)/3
def saldo (c e : ℕ) := min 7 (c+e-2)
def valida (x c e : ℕ) : Bool :=
  decide (2≤c+e ∧ (2^e*x%9=4 ∨ 2^e*x%9=7))
def cuota (x c e : ℕ) := coef e*valor (hijo x e) (saldo c e)

def cuenta (x c : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => cuenta x c f i + if valida x c (i+1) then f (i+1) else 0

def verifica (c x : ℕ) : Bool :=
  (x%3 == 0) || decide (W ≤ 56*valor x c ∧ valor x c ≤ W ∧
    cuenta x c (fun _ => 1) 12 ≤ 4 ∧ U*valor x c ≤ cuenta x c (cuota x c) 12)

def hijos (x c : ℕ) := {e∈Icc 1 12 | valida x c e}

theorem suma (x c : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    cuenta x c f n = ∑ e∈(Icc 1 n).filter (fun e => valida x c e), f e := by
  rw [sum_filter]
  induction n with
  | zero => simp [cuenta]
  | succ n ih =>
    rw [cuenta,ih]
    rw [Finset.sum_Icc_succ_top (by omega : 1≤n+1)]

theorem cantidad (x c : ℕ) : cuenta x c (fun _ => 1) 12 = #(hijos x c) := by
  rw [suma]
  simp [hijos]

theorem cubos (e : ℕ) (he : 1≤e) (ht : e≤12) :
    coef e*B^e ≤ A*U^e := by
  interval_cases e <;> decide +kernel

#print axioms suma
#print axioms cantidad
#print axioms cubos
end Rapidez
