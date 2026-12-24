import CodexBAvocetasTodosLosLargosFinitosPeroNingunaProgresionCompleta

/- Codex B · R1590 · Avocetas. Un solo coeficiente separa cualesquiera dos pendientes distintas cuando los relojes no superan H, sea cual sea el orden de las fechas. -/
namespace CodexBAvocetasCompararDosRelojesEnCualquierOrden
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa origen)
open CodexBAvocetasElCocienteDeUnaDiferencia (Razon baja)
open CodexBAvocetasElCosteDePerderSinUnSocioMenor (cancela)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope)
open CodexBAvocetasElCocientePorEncimaDeLaPotenciaDeDos (Superior)
open CodexBAvocetasElFactorMinimoPorLaDerecha (techo)
open CodexBAvocetasLaHipotesisDeRhinParaElCorte (Rhin)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasElDescensoYLaHoraDelPrimerSocio (eje)
open CodexBAvocetasElResiduoDeLaImagenSigueDebajo (corto)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}

def coef (H : ℕ) := max (tope H) (techo H)
def borde (H : ℕ) := coef H*H/3

theorem izquierda (H : ℕ) : Razon H (coef H) :=
  (CodexBAvocetasLaMenorRazonEnteraParaCadaPiso.minimo ..).mp (le_max_left ..)

theorem derecha (H : ℕ) : Superior H (coef H) :=
  (CodexBAvocetasElFactorMinimoPorLaDerecha.minimo ..).mp (le_max_right ..)

theorem separa (l : k≤H) (t : d≤H) (a : 2^k*3^w<2^d*3^u) :
    (coef H+1)*(2^k*3^w)≤coef H*(2^d*3^u) := by
  rcases le_total k d with z|z
  · exact CodexBAvocetasLaVentajaDeUnRivalMasRapido.escala (baja (izquierda H) t) z a
  have p : Superior k (coef H) := fun m h=>derecha H m (h.trans l)
  exact CodexBAvocetasElCocientePorEncimaDeLaPotenciaDeDos.escala p z a

theorem largo (h : borde H<n) : coef H*H<3*n := by
  unfold borde at h
  omega

theorem grado (h : Rhin) (H : ℕ) : 3*borde H≤H^15 := by
  by_cases t : 2≤H
  · have a : coef H≤H^14 := max_le
      (CodexBAvocetasLaCotaPolinomicaDeLaRazon.grado h (by omega)) (CodexBAvocetasUnMargenPolinomicoParaElPeriodo.grado h t)
    rw [borde,pow_succ]
    exact (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_right H a)
  have s : H=0 ∨ H=1 := by omega
  rcases s with rfl|rfl <;> decide

end CodexBAvocetasCompararDosRelojesEnCualquierOrden
#print axioms CodexBAvocetasCompararDosRelojesEnCualquierOrden.izquierda
#print axioms CodexBAvocetasCompararDosRelojesEnCualquierOrden.derecha
#print axioms CodexBAvocetasCompararDosRelojesEnCualquierOrden.separa
#print axioms CodexBAvocetasCompararDosRelojesEnCualquierOrden.largo
#print axioms CodexBAvocetasCompararDosRelojesEnCualquierOrden.grado
