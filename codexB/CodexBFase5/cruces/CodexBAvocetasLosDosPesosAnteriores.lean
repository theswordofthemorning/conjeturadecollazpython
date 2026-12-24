import CodexBAvocetasSinMargenDeAltura

/- Codex B · R1318 · Avocetas. Una pregunta original puede quedar hasta dos pesos por debajo del peso crítico. -/
namespace CodexBAvocetasLosDosPesosAnteriores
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

theorem ancho_peso (v : 2^d<4*3^w) : umbral d≤w+2 := by
  rw [ley,pow_add,mul_comm]
  exact v.le.trans (Nat.mul_le_mul_right _ (by decide))

theorem bajo (a : w<umbral d) : d.choose w≤2*d.choose (w+1) := by
  have l := techo d
  have b := posible d
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<d-w)
  rw [←Nat.choose_succ_right_eq,mul_comm 2,mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem primero (d : ℕ) : d.choose (umbral d-1)≤2*central d := by
  by_cases h : umbral d=0
  · rw [central,h,Nat.sub_eq_zero_of_le (by decide : 0≤1)]
    omega
  have a := bajo (by omega : umbral d-1<umbral d)
  rwa [Nat.sub_add_cancel (by omega : 1≤umbral d)] at a

theorem segundo (d : ℕ) : d.choose (umbral d-2)≤4*central d := by
  by_cases h : umbral d≤1
  · rw [Nat.sub_eq_zero_of_le (by omega : umbral d≤2),Nat.choose_zero_right]
    have := positivo d
    omega
  have a := bajo (by omega : umbral d-2<umbral d)
  rw [show umbral d-2+1=umbral d-1 by omega] at a
  have := primero d
  omega

end CodexBAvocetasLosDosPesosAnteriores
#print axioms CodexBAvocetasLosDosPesosAnteriores.ancho_peso
#print axioms CodexBAvocetasLosDosPesosAnteriores.bajo
#print axioms CodexBAvocetasLosDosPesosAnteriores.primero
#print axioms CodexBAvocetasLosDosPesosAnteriores.segundo
