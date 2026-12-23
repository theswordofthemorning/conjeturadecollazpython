import CodexBDosLetrasQueVuelven

/- Codex B · R191. Cota entera para toda órbita que elude el 1.
   Las fracciones 1054/665 y 2593/1636 permiten reconocer sin
   logaritmos el signo de la pendiente en una vuelta corta. -/
namespace CodexBPendienteDeLosSitios
open Salidas (iterar T)
open Reinicios (peso)
open IgualdadIdentitaria (Identicos identicos_trans llega_a_1_iff)
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U impares largo)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x i p l : ℕ}
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4000

theorem superior : (1769473:ℕ)^1636 < 2^2593 * 589824^1636 := by decide +kernel
theorem inferior : (2:ℕ)^1054 < 3^665 := by decide +kernel

theorem salta (h : 1636*l≤2593*p) (k : p<1636) : 665*l≤1054*p := by
  by_contra! t
  have e : 1636*(665*l)+0≤1636*(1054*p)+p := by
    have f := Nat.mul_le_mul_left 665 h
    omega
  omega

theorem expande (a : 0<l) (h : 1636*l≤2593*p) (k : p<1636) : 2^l < 3^p := by
  have f := salta h k
  have e : (2^l)^665 < (3^p)^665 := by
    rw [←pow_mul,←pow_mul,mul_comm l,mul_comm p]
    calc
      _ ≤ 2^(1054*p) := Nat.pow_le_pow_right (by decide) f
      _ < 3^(665*p) := by
        rw [pow_mul,pow_mul]
        exact Nat.pow_lt_pow_left inferior (by omega)
  exact lt_of_not_ge fun t=>e.not_ge (Nat.pow_le_pow_left t _)

theorem suelo (q : 0<x) (h : ¬Identicos x 1) : 589824≤x :=
  le_of_not_gt fun r=>h ((llega_a_1_iff _).mp (BasesPadres.intervalo _ q r))

theorem impar (q : 589824≤x) : (3*x+1)^1636 ≤ 2^2593*x^1636 := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<589824^1636)
  calc
    _ = (589824*(3*x+1))^1636 := (mul_pow ..).symm
    _ ≤ (1769473*x)^1636 := Nat.pow_le_pow_left (by omega) _
    _ ≤ 2^2593*589824^1636*x^1636 := by
      rw [mul_pow];exact Nat.mul_le_mul_right _ superior.le
    _ = _ := by rw [mul_assoc, mul_left_comm]

theorem paso (q : 589824≤x) : 2^1636 * (T x)^1636 ≤ 2^(2593*(x%2))*x^1636 := by
  rw [←mul_pow,T]
  split
  next h => rw [h,show 2*(x/2)=x by omega,mul_zero,pow_zero,one_mul]
  next h =>
    rw [show x%2=1 by omega,mul_one,show 2*((3*x+1)/2)=3*x+1 by omega]
    exact impar q

theorem sube (q : 0<x) (h : ¬Identicos x 1) (n : ℕ) :
    2^(1636*n)*(iterar n x)^1636 ≤ 2^(2593*peso n x)*x^1636 := by
  induction n generalizing x with
  | zero => rw [iterar,peso]
  | succ n ih =>
    have e : Identicos x (T x) := (CodexBIdentidad.shortcut ..).mpr
      ⟨1,0,by rw [iterar,iterar,iterar]⟩
    have u := ih (x:=T x) (by rw [T];split <;> omega) (fun f=>h (identicos_trans e f))
    rw [iterar,peso,Nat.mul_succ,add_comm _ 1636,pow_add,mul_assoc]
    calc
      _ ≤ 2^1636*(2^(2593*peso n (T x))*(T x)^1636) := Nat.mul_le_mul_left _ u
      _ = 2^(2593*peso n (T x))*(2^1636*(T x)^1636) := mul_left_comm ..
      _ ≤ 2^(2593*peso n (T x))*(2^(2593*(x%2))*x^1636) :=
        Nat.mul_le_mul_left _ (paso (suelo q h))
      _ = _ := by rw [←mul_assoc,←pow_add,←mul_add,add_comm (peso ..)]

theorem enlace (q : Sitio x) (h : ¬Identicos x 1) :
    2^(1636*largo x)*(U x)^1636 ≤ 2^(2593*impares x)*x^1636 := by
  have e := sube (CodexBInduccionEnCincoLetras.positivo q) h (largo x)
  rw [(CodexBRetornoDeLetras.concreta_de q).2.2.2] at e
  exact e

end CodexBPendienteDeLosSitios
#print axioms CodexBPendienteDeLosSitios.superior
#print axioms CodexBPendienteDeLosSitios.inferior
#print axioms CodexBPendienteDeLosSitios.expande
#print axioms CodexBPendienteDeLosSitios.sube
#print axioms CodexBPendienteDeLosSitios.enlace
