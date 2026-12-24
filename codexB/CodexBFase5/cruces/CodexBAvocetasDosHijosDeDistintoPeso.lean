import CodexBAvocetasLosTresLevantamientosDeCadaResto

/- Codex B · R850 · Avocetas. La transición de un paso conserva la cantidad de antecedentes con peso fijado. El sumando impar sólo se admite donde existe el hijo correspondiente. -/
namespace CodexBAvocetasDosHijosDeDistintoPeso
open Finset
open Salidas (iterar T)
open Reinicios (peso)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasCuentaDeUnaFibra
open CodexBAvocetasPesosEnUnaBandaDeSesentaYCuatro
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso grupo paquetes
variable {s v h j w t k y : ℕ}

open CodexBAvocetasLosTresLevantamientosDeCadaResto (alturas cero maximo inicio multiplo)
open CodexBAvocetasCuatroPorImpar (ceros positivo)
open CodexBAvocetasDosRamasPorOchoPasos (par)

def cuota (j s y w : ℕ) :=
  if y%3=2 ∧ 3≤s then cuenta j (w-1) ((2*y-1)/3) else 0

theorem entrada (u : y%3=2) : Trazo 1 1 ((2*y-1)/3) y := by
  rw [Trazo,iterar,iterar,peso,peso,T]
  split <;> omega

theorem avanza (v : 0<w) (s j y : ℕ) :
    cuenta j w (2*y) + cuota j s y w ≤ cuenta (j+1) w y := by
  unfold cuota
  split
  · rename_i a
    rw [cuenta,cuenta,cuenta,←card_union_of_disjoint (disjuntos (by omega))]
    apply card_le_card
    apply union_subset
    · simpa only [pow_one,add_zero] using (incluye (j:=j) (w:=w) (ceros 1 y))
    simpa only [Nat.sub_add_cancel v] using
      (incluye (j:=j) (w:=w-1) (entrada a.1))
  simpa using par j w 1 y

theorem suma {H a b x z : ℕ} (p : 33*H≤25*(a+b)) (c : x+z≤t)
    (u : 33^j*a≤25^j*4095*x) (v : 33^j*b≤25^j*4095*z) :
    33^(j+1)*H≤25^(j+1)*4095*t := by
  calc
    _ = 33^j*(33*H) := by rw [pow_succ,mul_assoc]
    _ ≤ 33^j*(25*(a+b)) := Nat.mul_le_mul_left _ p
    _ = 25*(33^j*a+33^j*b) := by ring
    _ ≤ 25*(25^j*4095*x+25^j*4095*z) := Nat.mul_le_mul_left _ (Nat.add_le_add u v)
    _ = 25^(j+1)*4095*(x+z) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ c

end CodexBAvocetasDosHijosDeDistintoPeso
#print axioms CodexBAvocetasDosHijosDeDistintoPeso.entrada
#print axioms CodexBAvocetasDosHijosDeDistintoPeso.avanza
#print axioms CodexBAvocetasDosHijosDeDistintoPeso.suma
