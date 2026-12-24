import CodexBAvocetasTodaLaRamaPuedeLeerseEnUnaVentanaAcotada

/- Codex B · R1889 · Avocetas. Con pérdida de a lo sumo k novenos, de los primeros dos k más un bloques disjuntos queda al menos uno sin desperfectos de peso. -/
namespace CodexBAvocetasUnBloqueLibreDePosicionesDefectuosas
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le monotono)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa estricto distinta)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza mismo_resto)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase rango positiva)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (unica cambia diferente)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa iguala fase_mayor)
open CodexBAvocetasLasDosOrientacionesNoPuedenCoincidir (reloj)
open CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos (cupo ultima le_ultima activa_ultima)
open CodexBAvocetasElPrimerRivalDelPropioDestino (estricta real_cero)
open CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva (Base)
open CodexBAvocetasElPeriodoMinimoParaLaFechaPropiaCero (turno)
open CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores (Comun)
open CodexBAvocetasLaFormulaCompletaDelPeriodoDeLosDosRelojes (periodo minimo_periodo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {α β γ θ ω : ℚ}
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior resta bajo orden perfil posible Extremo existe)
open CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas (desde retrocede inversa preparados certificado)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (congruentes alcance misma_respuesta Dura Atajo divide)
open CodexBAvocetasUnaSolaFronteraParaLaPruebaInversa (baja sube incompatibles certificado_todo resultado)
open CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa (tres_fases recorta Record Guia retroceso extremo)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (limite)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (decide_rectangulo)
open CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno (Intervalo)
open CodexBAvocetasUnPlazoFijoParaCualquierPosicionInicial (frecuente)
open Finset
open CodexBAvocetasUnAtajoDeLaRamaInversaObligaAUnEncuentro (supera gana llega_real)
open CodexBAvocetasTodaLaRamaPuedeLeerseEnUnaVentanaAcotada (fase_menor maxima ventana registros)
open CodexBAvocetasElPrecioDeCadaPrefijoPorEncimaDelMinimo (defectos)
open CodexBAvocetasCuantosDesviosPermiteLaCercaniaAlMaximo (precio)
open CodexBAvocetasElOrigenDeTodaClaseConPocosCambiosCreceExponencialmente (todos)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay)
open CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto (cima cumbre En)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (coste)

theorem libre {F : Finset ℕ} (t : F.card<A) : ∃r<A,∀i,r*B≤ i → i<(r+1)*B → i∉F := by
  by_contra! z
  have h : range A⊆F.image (fun i=>i/B) := by
    intro r l
    obtain ⟨i,p,q,b⟩ := z r (mem_range.mp l)
    have c : 0<B := by
      by_contra! u
      rw [show B=0 by omega,mul_zero] at q
      omega
    refine mem_image.mpr ⟨i,b,?_⟩
    have x := (Nat.le_div_iff_mul_le c).mpr p
    have y := (Nat.div_lt_iff_lt_mul c).mpr q
    omega
  exact t.not_ge (by simpa only [card_range] using (card_le_card h).trans card_image_le)

theorem pocos_defectos (v : En (d+1) ω n) (l : 9*ω≤(k:ℚ)) :
    (defectos (d+1) n).card≤2*k := by
  obtain ⟨x,_,h⟩ := hay (d+1)
  have p := v.2
  rw [cumbre h] at p
  have t := precio h v.1
  have r : ((defectos (d+1) n).card:ℚ)≤2*(k:ℚ) := by linarith only [t,l,p]
  exact_mod_cast r

theorem intacta (a : ventana L B) (v : En (d+1) ω n) (l : 9*ω≤(k:ℚ))
    (b : (2*k+1)*B≤d+1) :
    ∃e,L≤e ∧ e<(2*k+1)*B ∧ Record L e ∧ Guia L e n := by
  obtain ⟨r,u,t⟩ := libre (B:=B) (Nat.lt_succ_of_le (pocos_defectos v l))
  obtain ⟨e,p,q,g⟩ := a (r*B)
  have z := Nat.mul_le_mul_right B (show r+1≤2*k+1 from u)
  rw [Nat.succ_mul] at z
  refine ⟨e,by omega,by omega,g,?_⟩
  intro i j
  have h : e-i∉defectos (d+1) n := t _ (by omega) (by rw [Nat.succ_mul];omega)
  have w := limite v.1 (show e-i<d+2 by omega)
  exact le_antisymm (le_of_not_gt fun y=>h (mem_filter.mpr
    ⟨mem_range.mpr (by omega),y⟩)) w

end CodexBAvocetasUnBloqueLibreDePosicionesDefectuosas
#print axioms CodexBAvocetasUnBloqueLibreDePosicionesDefectuosas.libre
#print axioms CodexBAvocetasUnBloqueLibreDePosicionesDefectuosas.pocos_defectos
#print axioms CodexBAvocetasUnBloqueLibreDePosicionesDefectuosas.intacta
