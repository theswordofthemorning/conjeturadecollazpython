import CodexBAvocetasDoceCargosConsecutivos

/- Codex B · R1213 · Avocetas. La suma normalizada de todos los cargos máximos es a lo sumo el peso menos un cuarto para cualquier peso positivo. -/
namespace CodexBAvocetasUnaUnidadPorPasoImpar
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite partes impar)
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste pesado fuerte)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista primera_impar testigo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElMayorSaltoEnCadaPeso (avanza salto cargo tramo antes)
open CodexBAvocetasDoceCargosConsecutivos (bloque suma doce)

theorem base (h : 0<w) (u : w≤12) : 4*cargo w+3^w≤4*w*3^w := by
  interval_cases w <;> decide +kernel

theorem anade (h : 4*cargo w+3^w≤4*w*3^w) :
    4*cargo (w+12)+3^(w+12)≤4*(w+12)*3^(w+12) := by
  have b := doce (tramo w).1 (tramo w).2
  rw [suma,pow_add]
  calc
    _ = 3^12*(4*cargo w+3^w)+4*bloque (3^w) (salto w) 12 := by ring
    _ ≤ 3^12*(4*w*3^w)+4*(12*3^12*3^w) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ b)
    _ = _ := by ring

theorem total (h : 0<w) : 4*cargo w+3^w≤4*w*3^w := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases l : w≤12
    · exact base h l
    have b := anade (ih (w-12) (by omega) (by omega))
    rwa [Nat.sub_add_cancel (by omega : 12≤w)] at b

end CodexBAvocetasUnaUnidadPorPasoImpar
#print axioms CodexBAvocetasUnaUnidadPorPasoImpar.base
#print axioms CodexBAvocetasUnaUnidadPorPasoImpar.anade
#print axioms CodexBAvocetasUnaUnidadPorPasoImpar.total
