import CodexBAvocetasElPrimerPesoQueCompensaLaAltura

/- Codex B · R1316 · Avocetas. El coeficiente del peso crítico crece a lo sumo por un factor tres. -/
namespace CodexBAvocetasElCambioDeUnPisoAlSiguiente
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

theorem igual (h : umbral (d+1)=umbral d) :
    central (d+1)*(d+1-umbral d)=central d*(d+1) := by
  rw [central,central,h,Nat.choose_mul_succ_eq]

theorem uno (h : umbral (d+1)=umbral d+1) :
    central (d+1)*(umbral d+1)=central d*(d+1) := by
  rw [central,central,h,←Nat.add_one_mul_choose_eq,mul_comm]

theorem crece (d : ℕ) : central d≤central (d+1) := by
  rcases sube d with h|h
  · rw [central,central,h]
    exact Nat.choose_le_succ ..
  rw [central,central,h,Nat.choose_succ_succ]
  exact Nat.le_add_right _ _

theorem tres (d : ℕ) : central (d+1)≤3*central d := by
  have a := techo d
  have b := piso d
  have l := posible d
  rcases sube d with h|h
  · apply Nat.le_of_mul_le_mul_right _ (by omega : 0<d+1-umbral d)
    rw [igual h,mul_comm 3,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<umbral d+1)
  rw [uno h,mul_comm 3,mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem varios (m n : ℕ) : central (m+n)≤3^n*central m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [←Nat.add_assoc,pow_succ',mul_assoc]
    exact (tres _).trans (Nat.mul_le_mul_left 3 ih)

end CodexBAvocetasElCambioDeUnPisoAlSiguiente
#print axioms CodexBAvocetasElCambioDeUnPisoAlSiguiente.igual
#print axioms CodexBAvocetasElCambioDeUnPisoAlSiguiente.uno
#print axioms CodexBAvocetasElCambioDeUnPisoAlSiguiente.crece
#print axioms CodexBAvocetasElCambioDeUnPisoAlSiguiente.tres
#print axioms CodexBAvocetasElCambioDeUnPisoAlSiguiente.varios
