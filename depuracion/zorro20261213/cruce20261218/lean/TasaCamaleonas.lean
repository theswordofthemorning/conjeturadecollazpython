import SaltoTipico
import BalanceFases
import QuinceFases

/-!
  Descomposición exacta del coste mínimo usando el autómata original.
  El estado inicial cobra el primer tramo. La corrección terminal queda
  entre cero y uno, sin una constante que dependa del origen.
-/
namespace Baile
open Finset Salidas Auditoria TresPistas Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}

open Camaleonas

def mediaC : ℝ := (tarifa:ℝ)/base

def variableC (s : Estado) (b : Bool) : ℝ :=
  ((pago s b:ℝ)-valor s-tarifa)/base

theorem centra (s : Estado) : variableC s true = -variableC s false := by
  have h : (pago s false:ℝ)+pago s true=2*((valor s:ℝ)+tarifa) := by
    exact_mod_cast (balance s).2.2.1
  unfold variableC
  rw [←neg_div]
  exact congrArg (· / (base:ℝ)) (by linarith only [h])

theorem limita (s : Estado) (b : Bool) : |variableC s b| ≤ 1/2 := by
  have hp : (0:ℝ)<base := by norm_num [base]
  obtain ⟨ha,hb⟩ := (balance s).2.2.2 b
  have h1 : (pago s b:ℝ)≤valor s+(tarifa:ℝ)+tope := by exact_mod_cast ha
  have h2 : (valor s:ℝ)+tarifa≤pago s b+(tope:ℝ) := by exact_mod_cast hb
  have h3 : 2*(tope:ℝ)≤base := by norm_num [tope,base]
  rw [variableC,abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
  constructor <;> linarith only [h1,h2,h3]

theorem tiene_bits (b : ℕ) (hb : b<2) :
    ∃ z C, Odd C ∧ ∀ i, T (b+2*i)=z+C*i := by
  obtain ⟨z,C,hc,he⟩ := sesgo 1 b
  rw [pow_one,Nat.mod_eq_of_lt hb] at he
  exact ⟨z,C,hc,he⟩

def lector : Juego Estado where
  paso := T
  libre := tiene_bits
  mueve s b := avanza s (bit b)
  gana s b := variableC s (bit b)
  centra s := centra s
  limita s := limita s false

def finalC (s : Estado) (k x : ℕ) := valor (fin s (bits k x))

theorem cuentaC (s : Estado) (k x : ℕ) :
    lector.saldo s k x = (coste s (bits k x):ℝ) - k*mediaC +
      ((finalC s k x:ℝ)-valor s)/base := by
  have hp : (base:ℝ)≠0 := by norm_num [base]
  induction k generalizing s x with
  | zero => simp [Juego.saldo,finalC,bits,coste,fin]
  | succ k ih =>
    have e : bit (x%2)=bit x := by simp [bit]
    rw [Juego.saldo,ih]
    change variableC s (bit (x%2)) +
        ((coste (avanza s (bit (x%2))) (bits k (T x)):ℝ) - k*mediaC +
        ((finalC (avanza s (bit (x%2))) k (T x):ℝ)-valor (avanza s (bit (x%2))))/base) = _
    rw [e]
    simp only [variableC,pago,mediaC,finalC,bits,coste,fin]
    push_cast
    field_simp
    ring

theorem saldoC (k x : ℕ) :
    lector.saldo 0 k x ≤ (Camaleonas.tramos k x:ℝ)-k*mediaC ∧
    (Camaleonas.tramos k x:ℝ)-k*mediaC < lector.saldo 0 k x+1 := by
  have hp : (0:ℝ)<base := by norm_num [base]
  have hx : (0:ℝ)<finalC 0 k x := Nat.cast_pos.mpr (balance _).1
  have hu : (finalC 0 k x:ℝ)≤base := Nat.cast_le.mpr (balance _).2.1
  rw [cuentaC,show valor 0=base by decide +kernel]
  unfold Camaleonas.tramos R
  constructor
  · exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le)
  rw [add_assoc,lt_add_iff_pos_right,←div_self hp.ne',←add_div]
  exact div_pos (by linarith) hp

theorem tasaC : mediaC=718234/2905901 ∧ 24716/100000<mediaC ∧
    mediaC<24717/100000 := by norm_num [mediaC,tarifa,base]

#print axioms centra
#print axioms limita
#print axioms tiene_bits
#print axioms cuentaC
#print axioms saldoC
#print axioms tasaC
end
end Baile
