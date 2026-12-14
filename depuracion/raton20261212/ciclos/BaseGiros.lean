/- Interfaz mínima con el atajo. El argumento de rotaciones sólo requiere
   los cuatro módulos Salidas, PuenteFases, Copa y TresUnos. -/
import TresUnos
namespace Camaleonas.PasoGiro
open Salidas TresUnos

theorem producto_pesos (i j x : Nat) :
    peso (i+j) x=peso i x+peso j (iterar i x) := by
  induction i generalizing x with
  | zero => simp [peso,iterar]
  | succ i ih => rw [Nat.succ_add,peso,peso,iterar,ih]; omega

theorem longitud_peso (n x : Nat) : peso n x≤n := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih => have := ih (T x); rw [peso]; omega

theorem iterado_positivo {x : Nat} (hx : 0<x) (n : Nat) : 0<iterar n x := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    rw [iterar]
    apply ih
    unfold T
    split <;> omega

theorem vueltas {x n : Nat} (h : iterar n x=x) (i : Nat) : iterar (n*i) x=x := by
  induction i with
  | zero => simp [iterar]
  | succ i ih => rw [Nat.mul_succ,sumar,ih,h]

end Camaleonas.PasoGiro
