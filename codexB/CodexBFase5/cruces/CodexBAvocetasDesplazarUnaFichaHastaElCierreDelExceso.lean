import CodexBAvocetasDosVecesLaLongitudBinariaSinHipotesisDeAcuerdo

/- Codex B · R1747 · Avocetas. Se reserva una ficha hasta el fin de cada tramo con exceso. Toda arista con un extremo excesivo queda pagada. -/
namespace CodexBAvocetasDesplazarUnaFichaHastaElCierreDelExceso
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasUnaRepeticionDescartaLaRama (vuelta)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasElErrorDeLosPrimerosBits (diferencia)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo limite Ras)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema)
open CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado (inferior)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (altura)
open CodexBAvocetasComoSeOrdenanDosTrozosDePesoMinimo (Ventana)
open CodexBAvocetasUnNumeroEntreCeroYElLargoParaTodaLaVentana (lugar chico iguales)
open CodexBAvocetasCuantasFechasSeguidasPuedenTenerPesoMinimo (colision)
open CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra (gasto total)
open CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores (desigual)
open CodexBAvocetasCadaBloqueConUnExcesoInteriorPagaDosFichas (dos)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasLaDiferenciaEnteraAlVolverDespuesDeUnPrefijoComun (dos_cierres tras_resto)
open CodexBAvocetasCuantoDebeVariarElFinalDeDosPuntosPeriodicos (margen exige separa)
open CodexBAvocetasDosUltimasParidadesNoBastanParaQueDifieranDosPuntosDelCiclo (ocho cinco extras dos_pasadas)
open CodexBAvocetasNingunaVueltaCortaPuedeEmpezarEnUnaCopiaSinExceso (alarga periodo)
open CodexBAvocetasGirarUnCicloConservaElPesoYPuedeAcortarElPeriodo (gira pesos recorta corta)
open CodexBAvocetasUnaVueltaDentroDeLaGuiaTerminaEnUno (pequena prohibida imposible)
open CodexBAvocetasDosVecesLaLongitudBinariaSinHipotesisDeAcuerdo (defecto falla)

def marca (i x y : ℕ) := if peso i x<peso i y then 1 else 0
def cargo (i x y : ℕ) := gasto i x y+marca i x y-marca (i+1) x y

theorem paga (i x y : ℕ) :
    cargo i x y+marca (i+1) x y=gasto i x y+marca i x y := by
  unfold cargo
  exact Nat.sub_add_cancel (by unfold marca gasto;split_ifs <;> omega)

theorem cubre (t : peso i x<peso i y ∨ peso (i+1) x<peso (i+1) y) :
    1≤cargo i x y := by
  have a := partes i y
  have b := Nat.mod_lt (iterar i y) (by decide : 0<2)
  unfold cargo gasto marca CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra.avanza
  split_ifs <;> omega

theorem total_cargo (d x y : ℕ) :
    (∑i ∈ range d,cargo i x y)+marca d x y=total d x y := by
  induction d with
  | zero => simp [marca,total,peso]
  | succ d ih =>
    have p := paga d x y
    unfold total at ih ⊢
    rw [sum_range_succ,sum_range_succ]
    omega

end CodexBAvocetasDesplazarUnaFichaHastaElCierreDelExceso
#print axioms CodexBAvocetasDesplazarUnaFichaHastaElCierreDelExceso.paga
#print axioms CodexBAvocetasDesplazarUnaFichaHastaElCierreDelExceso.cubre
#print axioms CodexBAvocetasDesplazarUnaFichaHastaElCierreDelExceso.total_cargo
