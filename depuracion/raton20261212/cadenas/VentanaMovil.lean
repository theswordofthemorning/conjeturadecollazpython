/- Comparación de una órbita y su desplazamiento d. Al cambiar el
   peso de la ventana cambia el denominador de su punto fijo. -/
import RotacionesCamaleonas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Camaleonas.Movil
open Salidas TresUnos
variable {d n x : ℕ}

def distancia (d n x : ℕ) := desacuerdos n x (iterar d x)
def divisor (d x : ℕ) : ℤ := 3^peso d x - 2^d
def salto (d x : ℕ) : ℤ := 2^d*((iterar d x:ℤ)-x)

theorem correr (d x : ℕ) : iterar d (T x)=T (iterar d x) := by
  have he := sumar d 1 x
  simpa [iterar] using he

theorem inicio_distancia (d n x : ℕ) :
    distancia d (n+1) x =
      (if x%2=iterar d x%2 then 0 else 1) + distancia d n (T x) := by
  unfold distancia desacuerdos
  rw [ventajas,ventajas,correr]
  unfold ventaja
  split_ifs <;> omega

theorem mismo_divisor (h : x%2=iterar d x%2) : divisor d x=divisor d (T x) := by
  have hp := PasoGiro.producto_pesos d 1 x
  rw [peso,peso,peso] at hp
  unfold divisor
  rw [show peso d x=peso d (T x) by omega]

theorem cota_divisor (d x : ℕ) : (divisor d x).natAbs ≤ 3^d := by
  have h : (3:ℤ)^peso d x≤3^d := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<3) (PasoGiro.longitud_peso d x)
  have h' : (2:ℤ)^d≤3^d := by exact_mod_cast Nat.pow_le_pow_left (by decide : 2≤3) d
  have ha : 0≤(3:ℤ)^peso d x := by positivity
  have hb : 0≤(2:ℤ)^d := by positivity
  have hc : (3:ℤ)^d=↑((3:ℕ)^d) := by simp
  unfold divisor
  omega

theorem divisor_ne (hd : 0<d) (x : ℕ) : divisor d x≠0 := by
  intro he
  have h : (3:ℕ)^peso d x=2^d := by exact_mod_cast sub_eq_zero.mp he
  have hc := (show Nat.Coprime 2 3 by decide).pow_right (peso d x)
  rw [h] at hc
  exact absurd (hc.eq_one_of_dvd (dvd_pow_self 2 hd.ne')) (by decide)

def Multiplo (d n x : ℕ) (E : ℤ) : Prop := ∀ i≤n, divisor d (iterar i x) ∣ E

theorem comun (hd : 0<d) (n x : ℕ) :
    ∃ E : ℤ, E≠0 ∧ Multiplo d n x E ∧ E.natAbs ≤ (3^d)^(distancia d n x+1) := by
  induction n generalizing x with
  | zero =>
    refine ⟨divisor d x,divisor_ne hd _,?_,?_⟩
    · intro i hi
      simp [show i=0 by omega,iterar]
    · simpa [distancia,desacuerdos,ventajas] using cota_divisor d x
  | succ n ih =>
    obtain ⟨E,he,hm,hb⟩ := ih (T x)
    rw [inicio_distancia]
    split
    next h =>
      refine ⟨E,he,?_,by simpa using hb⟩
      rintro (_|i) hi
      · rw [iterar,mismo_divisor h]
        exact hm 0 (by omega)
      · exact hm i (by omega)
    next h =>
      refine ⟨E*divisor d x,mul_ne_zero he (divisor_ne hd _),?_,?_⟩
      · rintro (_|i) hi
        · rw [iterar]; exact dvd_mul_left _ _
        · rw [iterar]; exact dvd_mul_of_dvd_left (hm i (by omega)) _
      · rw [Int.natAbs_mul,Nat.add_comm 1,pow_succ]
        exact Nat.mul_le_mul hb (cota_divisor d x)

#print axioms comun
end Camaleonas.Movil
