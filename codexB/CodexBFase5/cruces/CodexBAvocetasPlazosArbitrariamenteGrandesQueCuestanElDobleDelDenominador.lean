import CodexBAvocetasElOrigenPequenoPagaPorCadaBloqueInicial

/- Codex B · R1739 · Avocetas. Hay denominadores a arbitrariamente grandes en que se puede tomar L igual a a menos dos y el bloque tiene longitud exacta dos veces a. -/
namespace CodexBAvocetasPlazosArbitrariamenteGrandesQueCuestanElDobleDelDenominador
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasUnaRepeticionDescartaLaRama (vuelta)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite siguiente Ras)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay)
open CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado (inferior)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (altura)
open CodexBAvocetasComoSeOrdenanDosTrozosDePesoMinimo (Ventana)
open CodexBAvocetasCuantasFechasSeguidasPuedenTenerPesoMinimo (colision)
open CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra (gasto total avanza)
open CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores (desigual)
open CodexBAvocetasCuandoSeRepiteTodoElPrincipioDeLaPalabraMinima (Copia)
open CodexBAvocetasElSiguientePasoQueCambiaLaFraccionInferior (Salto hay_salto)
open CodexBAvocetasElMenorPlazoParaEncontrarElPrefijoCompleto (encuentra)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasNingunaVueltaCortaPuedeEmpezarEnUnaCopiaSinExceso (alarga periodo sin_vuelta)
open CodexBAvocetasUnaVentanaDeMinimosNoPuedeDurarTanto (longitud impide no_cabe falta)
open CodexBAvocetasCadaBloqueConUnExcesoInteriorPagaDosFichas (pasos dos bloque)
open CodexBAvocetasElOrigenPequenoPagaPorCadaBloqueInicial (muchos precio evita)

theorem cofinal (N : ℕ) :
    ∃L a r b s,N≤L ∧ Salto (L+1) a r b s ∧ a=L+2 := by
  obtain ⟨a,r,b,s,h⟩ := hay_salto (show 0<N+1 by omega)
  have u := h.corta
  have q := h.par.derecha
  exact ⟨a-2,a,r,b,s,by omega,⟨h.par,h.orden,by omega,by omega⟩,by omega⟩

theorem ajustado (N : ℕ) :
    ∃L≥N,∀k y d x : ℕ,0<y → 0<k → Previa (d+2) y → Extrema (d+1) x →
      k*(2*L+4)≤d → 3*y+k*(2*L+4)+2≤2^L →
      (k:ℚ)<9*(coste (d+2) x-coste (d+2) y) := by
  obtain ⟨L,a,r,b,s,l,t,e⟩ := cofinal N
  have c : pasos L a=2*L+4 := by unfold pasos longitud;omega
  refine ⟨L,l,fun k y d x u g v h p q=>precio t u g v h ?_ ?_⟩
  · rwa [c]
  rwa [c]

end CodexBAvocetasPlazosArbitrariamenteGrandesQueCuestanElDobleDelDenominador
#print axioms CodexBAvocetasPlazosArbitrariamenteGrandesQueCuestanElDobleDelDenominador.cofinal
#print axioms CodexBAvocetasPlazosArbitrariamenteGrandesQueCuestanElDobleDelDenominador.ajustado
