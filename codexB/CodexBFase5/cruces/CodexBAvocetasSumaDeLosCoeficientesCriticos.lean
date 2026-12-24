import CodexBAvocetasNueveVecesElCoeficiente

/- Codex B · R1321 · Avocetas. Tras los primeros pisos la subida mínima permite contar hacia atrás por una progresión geométrica. -/
namespace CodexBAvocetasSumaDeLosCoeficientesCriticos
open Salidas (T iterar)
open Reinicios (peso)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite ancho)
open CodexBAvocetasLasFirmasNuevasQueResisten (Dificil testigo)
open CodexBAvocetasCuantasParejasHayEnLaLista (preguntas nuevas exacta)
open CodexBAvocetasLasListasQueSeCuentan (records pendientes cotas conserva)
open CodexBAvocetasLasDosContribucionesAUnPeso (pesados miembro)
open CodexBAvocetasCuantasPalabrasTienenCadaPeso (binomial)
open CodexBAvocetasElPrecioDeQuitarUnaFecha (proporcion)
open CodexBAvocetasElBinomialSeRecuperaConRecords (aproxima)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasMargenLogaritmicoParaLosRecords (gasto margen potencia vale coste)
open CodexBAvocetasElPrimerPesoQueCompensaLaAltura (umbral central ley suficiente piso techo posible positivo sube)
open CodexBAvocetasElCambioDeUnPisoAlSiguiente (igual uno crece tres varios)
open CodexBAvocetasUnaCotaExponencialParaLosRecords (crecen)
open CodexBAvocetasSinMargenDeAltura (factor alza minimo recorta mismo_piso)
open CodexBAvocetasLosDosPesosAnteriores (ancho_peso primero segundo)
open CodexBAvocetasLaColaDeLosPesosAltos (grupo altos alguno grupo_le altos_le)

theorem avanza (l : 4≤d) : 5*central d≤4*central (d+1) := by
  have b := piso d
  have c := techo (d+1)
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
  rcases sube d with h|h
  · rw [mul_assoc,←igual h,mul_comm 5,mul_comm 4,mul_assoc,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [mul_assoc,←uno h,mul_comm 5,mul_comm 4,mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem pequeno (l : d≤4) : (∑m∈range (d+1),central m)≤5*central d := by
  have u : Monotone central := monotone_nat_of_le_succ crece
  have b : ∀m∈range (d+1),central m≤central d :=
    fun _ a=>u (Nat.le_of_lt_succ (mem_range.mp a))
  have c := sum_le_sum b
  rw [sum_const,smul_eq_mul,card_range] at c
  exact c.trans (Nat.mul_le_mul_right _ (by omega))

theorem todos (d : ℕ) : (∑m∈range (d+1),central m)≤5*central d := by
  induction d with
  | zero => exact pequeno (by decide)
  | succ d ih =>
    by_cases l : d+1≤4
    · exact pequeno l
    have t := avanza (by omega : 4≤d)
    rw [sum_range_succ]
    omega

end CodexBAvocetasSumaDeLosCoeficientesCriticos
#print axioms CodexBAvocetasSumaDeLosCoeficientesCriticos.avanza
#print axioms CodexBAvocetasSumaDeLosCoeficientesCriticos.pequeno
#print axioms CodexBAvocetasSumaDeLosCoeficientesCriticos.todos
