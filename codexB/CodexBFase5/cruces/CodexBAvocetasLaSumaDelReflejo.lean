import CodexBAvocetasOchoYNueveEnRachasDeCualquierLargo

/- Codex B · R1102 · Avocetas. La suma de dos a la fecha dividido por tres al peso telescopa para el mapa de signo menos. Vale en cualquier órbita positiva, incluso si no entra en un ciclo. -/
namespace CodexBAvocetasLaSumaDelReflejo
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasReflejo (menos retro vivo simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLevantarElReflejo (partir)
open CodexBAvocetasDosRazones (pocos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
attribute [local irreducible] CodexBAvocetasReflejo.retro CodexBAvocetasPesoReflejado.cuenta
variable {a b c d e h i j k l m n p q r s t u v w x y z H W L M N P : ℕ}

open Finset

def razon (d k : ℕ) : ℚ := 2^d / 3^cuenta d k
def saldo (d k : ℕ) := razon d k*(4*retro d k-1)

theorem uno (h : 0<k) :
    2*((4:ℚ)*menos k-1)=3^(k%2)*(4*k-2) := by
  unfold menos
  rcases Nat.mod_two_eq_zero_or_one k with e|e
  · rw [ite_eq_left e,e,pow_zero]
    have a : ((k/2 : ℕ) : ℚ)*2=k := by exact_mod_cast (show k/2*2=k by omega)
    linarith
  rw [ite_eq_right (by omega),e,pow_one]
  have a : (((3*k-1)/2 : ℕ) : ℚ)*2+1=3*k := by
    exact_mod_cast (show (3*k-1)/2*2+1=3*k by omega)
  linarith

theorem baja (h : 0<k) (d : ℕ) : saldo (d+1) k+razon d k=saldo d k := by
  have p : retro (d+1) k=menos (retro d k) := by rw [(partir ..).1,retro,retro]
  have q : cuenta (d+1) k=cuenta d k+retro d k%2 := by
    rw [(partir ..).2,cuenta,cuenta,add_zero]
  unfold saldo razon
  rw [p,q,pow_add,pow_succ]
  have g := uno (vivo h d)
  field_simp
  linear_combination (3:ℚ)^cuenta d k*g

theorem identidad (h : 0<k) (d : ℕ) :
    (∑ j ∈ range d, razon j k)+saldo d k=4*(k : ℚ)-1 := by
  induction d with
  | zero => simp [saldo,razon,cuenta,retro]
  | succ d ih =>
    rw [sum_range_succ,add_assoc,add_comm (razon d k),baja h,ih]

theorem cota (h : 0<k) (d : ℕ) : (∑ j ∈ range d, razon j k)<4*(k : ℚ)-1 := by
  have r : 1≤(retro d k:ℚ) := by exact_mod_cast (show 1≤retro d k from vivo h d)
  have b : 0<saldo d k := mul_pos (by unfold razon;positivity) (by linarith)
  rw [←identidad h d]
  exact lt_add_of_pos_right _ b

end CodexBAvocetasLaSumaDelReflejo
#print axioms CodexBAvocetasLaSumaDelReflejo.uno
#print axioms CodexBAvocetasLaSumaDelReflejo.baja
#print axioms CodexBAvocetasLaSumaDelReflejo.identidad
#print axioms CodexBAvocetasLaSumaDelReflejo.cota
