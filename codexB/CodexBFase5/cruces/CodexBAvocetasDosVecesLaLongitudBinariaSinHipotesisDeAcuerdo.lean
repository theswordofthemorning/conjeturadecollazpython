import CodexBAvocetasUnaVueltaDentroDeLaGuiaTerminaEnUno

/- Codex B · R1746 · Avocetas. Con un origen mayor que uno y visitas pequeñas la guía completa falla en cada ventana de dos veces L más dos posiciones. -/
namespace CodexBAvocetasDosVecesLaLongitudBinariaSinHipotesisDeAcuerdo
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

theorem defecto (u : 1<n) (v : Previa h n) (t : 3*n+h+1≤2^L)
    (p : m+2*L+1<h) (w : Ventana (2*L+1) n m) : False := by
  obtain ⟨i,l,j,r,g,e⟩ := colision w
  have f (a : ℕ) (z : a≤L+1) : iterar (m+a) n<2^L :=
    (altura v (by omega) (w a (by omega))).trans_le t
  have c := e.eq_of_lt_of_lt (f i l) (f j r)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le g.le
  rw [←add_assoc] at c
  apply imposible u v (by omega) (by omega) c
  intro b s
  rw [add_assoc]
  exact w _ (by omega)

theorem falla (u : 1<n) (v : Previa h n) (t : 3*n+h+1≤2^L)
    (p : m+2*L+1<h) : ∃i<2*L+2,minimo (m+i)<peso (m+i) n := by
  by_contra! z
  exact defecto u v t p fun i a=>le_antisymm (z i (by omega)) (limite v (by omega))

end CodexBAvocetasDosVecesLaLongitudBinariaSinHipotesisDeAcuerdo
#print axioms CodexBAvocetasDosVecesLaLongitudBinariaSinHipotesisDeAcuerdo.defecto
#print axioms CodexBAvocetasDosVecesLaLongitudBinariaSinHipotesisDeAcuerdo.falla
