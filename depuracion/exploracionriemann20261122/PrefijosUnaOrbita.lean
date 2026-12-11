import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace PrefijosUnaOrbita

/-- Tras el primer impar, el numerador aditivo dividido por 2^r empieza en 1.
    Una nueva salida impar a distancia d+1 del primer impar lo actualiza así. -/
def siguiente (u d : Nat) := 3*u+2^(d+1)

def acumulado : List Nat → Nat
  | [] => 1
  | d :: antiguos => siguiente (acumulado antiguos) d

theorem conserva_impar (u d : Nat) (h : Odd u) : Odd (siguiente u d) := by
  obtain ⟨v,hv⟩ := h
  refine ⟨3*v+1+2^d, ?_⟩
  rw [siguiente,hv,pow_succ]
  ring

theorem acumulado_impar (fechas : List Nat) : Odd (acumulado fechas) := by
  induction fechas with
  | nil => exact ⟨0,rfl⟩
  | cons d fechas ih => exact conserva_impar _ _ ih

theorem mcd_prefijos (r d : Nat) (fechas : List Nat) :
    Nat.gcd (2^r * acumulado fechas) (2^r * siguiente (acumulado fechas) d) = 2^r := by
  rw [Nat.gcd_mul_left,siguiente,Nat.gcd_mul_right_add_right]
  have hc : Nat.Coprime (acumulado fechas) 2 := Nat.coprime_two_right.mpr (acumulado_impar fechas)
  rw [(hc.pow_right (d+1)).gcd_eq_one, Nat.mul_one]

/-- A cualquier distancia, el factor común sólo puede proceder del aditivo
    de la ventana intermedia. También cubre el caso de una ventana toda par. -/
theorem mcd_ventana (fechas : List Nat) (d s w : Nat) :
    Nat.gcd (acumulado fechas) (3^s*acumulado fechas + 2^d*w) =
    Nat.gcd (acumulado fechas) w := by
  rw [Nat.gcd_mul_right_add_right]
  have hc : Nat.Coprime (acumulado fechas) 2 := Nat.coprime_two_right.mpr (acumulado_impar fechas)
  exact (hc.symm.pow_left d).gcd_mul_left_cancel_right w

theorem coste_divisor (fechas : List Nat) (d s w h D : Nat)
    (ha : D ∣ acumulado fechas)
    (hb : D ∣ 3^s*acumulado fechas + 2^d*w)
    (hw : 0<w) (hcota : w < 3^h) : D < 3^h := by
  have hdiv := Nat.dvd_gcd ha hb
  rw [mcd_ventana] at hdiv
  exact lt_of_le_of_lt (Nat.le_of_dvd hw (dvd_trans hdiv (Nat.gcd_dvd_right _ _))) hcota

/-- La lista guarda la decisión más reciente al principio. -/
def aditivo : List Bool → Nat
  | [] => 0
  | true :: w => 3*aditivo w + 2^w.length
  | false :: w => aditivo w

theorem altura_aditivo (w : List Bool) : aditivo w + 2^w.length ≤ 3^w.length := by
  induction w with
  | nil => decide
  | cons bit w ih =>
    cases bit <;> simp only [aditivo,List.length_cons,pow_succ] <;> omega

theorem coste_palabra (fechas : List Nat) (d s D : Nat) (w : List Bool)
    (ha : D ∣ acumulado fechas)
    (hb : D ∣ 3^s*acumulado fechas + 2^d*aditivo w) (h : 0 < aditivo w) :
    D < 3^w.length := by
  apply coste_divisor fechas d s (aditivo w) w.length D ha hb h
  have h₁ := altura_aditivo w
  have h₂ : 0 < 2^w.length := Nat.pow_pos (by decide)
  omega

/-- Relación usada para cada diferencia en el Vandermonde de ventanas con una palabra común. -/
theorem diferencia_afin (a b h g v : Nat) :
    (v+g*b)-(v+g*a) = g*(b-a) ∧ (v+h*b)-(v+h*a) = h*(b-a) := by
  simp only [Nat.add_sub_add_left, Nat.mul_sub, true_and]

end PrefijosUnaOrbita

#print axioms PrefijosUnaOrbita.acumulado_impar
#print axioms PrefijosUnaOrbita.mcd_prefijos
#print axioms PrefijosUnaOrbita.diferencia_afin

#print axioms PrefijosUnaOrbita.mcd_ventana
#print axioms PrefijosUnaOrbita.coste_divisor

#print axioms PrefijosUnaOrbita.altura_aditivo
#print axioms PrefijosUnaOrbita.coste_palabra
