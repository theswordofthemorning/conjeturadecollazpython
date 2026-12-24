import CodexBAvocetasCuantasParejasHayEnLaLista

/- Codex B · R1191 · Avocetas. Incluyendo todas las alturas anteriores, el total de preguntas es a lo sumo tres veces dos elevado a diecinueve veinteavos de la altura. -/
namespace CodexBAvocetasDiecinueveVeinteavos
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma partes impar)
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste fuerte)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista estreno testigo)
open CodexBAvocetasLaListaExactaDeSalidas (Piso criterio escalon)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLaSumaSegunElPesoBinario (solo indice valor suma)
open CodexBAvocetasElPesoDeUnaFirmaDificil (candidatos factor cota)
open CodexBAvocetasCuantasParejasHayEnLaLista (nuevas preguntas cuenta cubre)

def sumaTotal (d : ℕ) := ∑j∈range (d+1), (candidatos j).card

theorem raiz (d : ℕ) :
    (sumaTotal d)^2*factor^d≤9*(571^2)^d := by
  induction d with
  | zero =>
    decide +kernel
  | succ d ih =>
    have r : sumaTotal (d+1)=sumaTotal d+(candidatos (d+1)).card := by
      rw [sumaTotal,sum_range_succ];rfl
    have a (x y : ℕ) : (x+y)^2≤2*x^2+2*y^2 := by
      rcases le_total x y with h|h <;> nlinarith [Nat.mul_le_mul h h]
    calc
      _ ≤ (2*(sumaTotal d)^2+2*(candidatos (d+1)).card^2)*factor^(d+1) := by
        rw [r]
        exact Nat.mul_le_mul_right _ (a ..)
      _ = 2*((sumaTotal d)^2*factor^d)*factor+
          2*((candidatos (d+1)).card^2*factor^(d+1)) := by rw [pow_succ];ring
      _ ≤ 2*(9*(571^2)^d)*factor+2*(4*362^2*(571^2)^d) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ih))
            (Nat.mul_le_mul_left _ (cota d))
      _ = (2*9*factor+8*362^2)*(571^2)^d := by ring
      _ ≤ (9*571^2)*(571^2)^d := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by rw [pow_succ];ring

theorem constante : (571^2)^10≤2^19*factor^10 := by decide +kernel

theorem potencia (l : n^2*factor^d≤9*(571^2)^d) :
    n^20≤3^20*2^(19*d) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0<(factor^10)^d by unfold factor;positivity)
  calc
    _ = (n^2*factor^d)^10 := by
      rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm 10 d]
    _ ≤ (9*(571^2)^d)^10 := Nat.pow_le_pow_left l _
    _ = 3^20*((571^2)^10)^d := by
      rw [mul_pow,←pow_mul (571^2) d 10,mul_comm d 10,pow_mul (571^2) 10 d];rfl
    _ ≤ 3^20*(2^19*factor^10)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left constante _)
    _ = _ := by rw [mul_pow,←pow_mul,mul_assoc]

theorem cota_total (d : ℕ) :
    (preguntas d).card^20≤3^20*2^(19*d) := by
  apply potencia
  exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (cuenta d) _)) (raiz d)

end CodexBAvocetasDiecinueveVeinteavos
#print axioms CodexBAvocetasDiecinueveVeinteavos.raiz
#print axioms CodexBAvocetasDiecinueveVeinteavos.constante
#print axioms CodexBAvocetasDiecinueveVeinteavos.potencia
#print axioms CodexBAvocetasDiecinueveVeinteavos.cota_total
