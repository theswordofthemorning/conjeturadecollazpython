/- Un presupuesto para cada pareja con referencias acotadas.
   El último tramo puede emparejarse con una palabra vacía. -/
import NegativasUnion
namespace Camaleonas.Uniones
open Salidas TresUnos PasoGiro CambiosFantasma Real
open PuenteFases (referencia)
variable {x n m a b G : ℕ} {δ K : ℝ}

structure Copia (G x n a : ℕ) : Prop where
  sigue : Sigue n x a
  entrada : a≤G
  salida : referencia n a≤G

inductive Cadena (G : ℕ) : ℕ → ℕ → ℕ → Prop where
  | vacia (x : ℕ) : Cadena G x 0 0
  | unir {x n a j m : ℕ} : Copia G x n a → Cadena G (iterar n x) j m →
      Cadena G x (n+j) (m+1)

noncomputable def velocidad := log 3-log 2
noncomputable def tarifa (δ : ℝ) := (1-δ)*log 2
noncomputable def razon (δ : ℝ) := 1+velocidad/tarifa δ

theorem velocidad_pos : 0<velocidad :=
  sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))

theorem tarifa_pos (hu : δ<1) : 0<tarifa δ :=
  mul_pos (sub_pos.mpr hu) (log_pos (by norm_num))

theorem altura (n x : ℕ) :
    2^n*(iterar n x+1)≤3^n*(x+1) := by
  induction n generalizing x with
  | zero => simp [iterar]
  | succ n ih =>
    have hl : 2*(T x+1)≤3*(x+1) := by unfold T; split <;> omega
    have ht := Nat.mul_le_mul_left 2 (ih (T x))
    rw [Nat.mul_left_comm 2 (3^n)] at ht
    rw [Nat.pow_succ',Nat.pow_succ,iterar,Nat.mul_assoc,Nat.mul_assoc (3^n)]
    exact Nat.le_trans ht (Nat.mul_le_mul_left _ hl)

theorem crecer (n x : ℕ) :
    log ((iterar n x:ℝ)+1)≤log ((x:ℝ)+1)+velocidad*n := by
  have hh : (2:ℝ)^n*((iterar n x:ℝ)+1)≤3^n*((x:ℝ)+1) := by exact_mod_cast altura n x
  have ht := log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow] at ht
  unfold velocidad
  linarith

def Tarifa (G : ℕ) (δ A : ℝ) : Prop :=
  ∀ {x n a m b : ℕ}, 0<x → Copia G x n a → Copia G (iterar n x) m b →
    tarifa δ*↑(n+m:ℕ)≤A+log ((x:ℝ)+1)

def DosCopias (δ K : ℝ) : Prop :=
  ∀ x n a m b : ℕ, 0<x → Sigue n x a → Sigue m (iterar n x) b →
    (2:ℝ)^((1-δ)*↑(n+m:ℕ))≤K*↑(x+a:ℕ)*↑(max 1 ((b:ℤ)-referencia n a).natAbs)

theorem precio_par (hk : 1≤K) (hd : DosCopias δ K) (G : ℕ) :
    ∃ A : ℝ, 0≤A ∧ Tarifa G δ A := by
  let C := K*((G:ℝ)+1)^2
  have hc : 1≤C :=
    one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ (by simp))
  have hp : 0<C := by linarith
  refine ⟨log C,log_nonneg hc,?_⟩
  intro x n a m b hx ha hb
  have hv := hd x n a m b hx ha.sigue hb.sigue
  have hu : (↑(x+a:ℕ):ℝ)≤(x+1:ℝ)*(G+1) := by
    exact_mod_cast (show x+a≤(x+1)*(G+1) by nlinarith [ha.entrada])
  have hw : (↑(max 1 ((b:ℤ)-referencia n a).natAbs):ℝ)≤G+1 := by
    exact_mod_cast (show max 1 ((b:ℤ)-referencia n a).natAbs≤G+1 by
      have := ha.salida; have := hb.entrada; omega)
  have hK : 0<K := by linarith
  have hf : (2:ℝ)^((1-δ)*↑(n+m:ℕ))≤C*((x:ℝ)+1) := by
    refine hv.trans ?_
    calc
      _ ≤ K*((x+1:ℝ)*(G+1))*(G+1) := by gcongr
      _ = _ := by unfold C; ring
  have ht := Real.log_le_log (by positivity) hf
  rw [Real.log_rpow (by norm_num),log_mul hp.ne' (by positivity)] at ht
  unfold tarifa
  linarith

#print axioms crecer
#print axioms precio_par
end Camaleonas.Uniones
