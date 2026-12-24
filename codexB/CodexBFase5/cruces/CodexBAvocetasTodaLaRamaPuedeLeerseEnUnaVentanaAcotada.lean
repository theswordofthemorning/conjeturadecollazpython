import CodexBAvocetasUnAtajoDeLaRamaInversaObligaAUnEncuentro

/- Codex B · R1888 · Avocetas. Para cada largo hay un límite uniforme de espera que deja la ventana completa tras el punto de partida y termina sobre todas las fases de ese largo. -/
namespace CodexBAvocetasTodaLaRamaPuedeLeerseEnUnaVentanaAcotada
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

theorem fase_menor (p : 0< i) : fase i<1 := by
  have v := diferente p 0
  rw [Nat.zero_add,show fase 0=1 by norm_num [fase,factor,show minimo 0=0 by decide +kernel]] at v
  exact (rango i).2.lt_of_ne v

theorem maxima (L : ℕ) : ∃θ : ℚ,1/3≤θ ∧ θ<1 ∧ ∀i,0< i → i≤L → fase i≤θ := by
  induction L with
  | zero => exact ⟨1/3,le_rfl,by norm_num,fun _ p q=>by omega⟩
  | succ L ih =>
    obtain ⟨z,a,b,r⟩ := ih
    refine ⟨max z (fase (L+1)),a.trans (le_max_left ..),
      max_lt b (fase_menor (Nat.succ_pos L)),fun i p q=>?_⟩
    rcases le_or_gt i L with t|t
    · exact (r i p t).trans (le_max_left ..)
    rw [show i=L+1 by omega]
    exact le_max_right ..

def ventana (L B : ℕ) := ∀j,∃d,j+L≤d ∧ d<j+B ∧ Record L d

theorem registros (L : ℕ) : ∃B,L<B ∧ ventana L B := by
  obtain ⟨θ,u,t,a⟩ := maxima L
  obtain ⟨H,p,z⟩ := frecuente (show Intervalo θ 1 from ⟨u,t,le_rfl⟩)
  refine ⟨L+H,by omega,fun j=>?_⟩
  obtain ⟨d,l,v,f,_⟩ := z (j+L)
  exact ⟨d,l,by omega,fun i r w=>(a i r w).trans_lt f⟩

end CodexBAvocetasTodaLaRamaPuedeLeerseEnUnaVentanaAcotada
#print axioms CodexBAvocetasTodaLaRamaPuedeLeerseEnUnaVentanaAcotada.fase_menor
#print axioms CodexBAvocetasTodaLaRamaPuedeLeerseEnUnaVentanaAcotada.maxima
#print axioms CodexBAvocetasTodaLaRamaPuedeLeerseEnUnaVentanaAcotada.registros
