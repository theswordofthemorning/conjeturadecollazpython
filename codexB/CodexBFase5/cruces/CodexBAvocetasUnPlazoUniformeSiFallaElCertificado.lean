import CodexBAvocetasUnBloqueLibreDePosicionesDefectuosas

/- Codex B · R1890 · Avocetas. Si la rama inversa admite un rival en H, todo presupuesto de pérdida tiene un largo y dos plazos uniformes que garantizan encuentros reales. -/
namespace CodexBAvocetasUnPlazoUniformeSiFallaElCertificado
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
open CodexBAvocetasUnBloqueLibreDePosicionesDefectuosas (libre pocos_defectos intacta)

def reloj (B k : ℕ) := (2*k+1)*B

def origen (B k : ℕ) := max (8*k+2) (borde (reloj B k))

def umbral (B k : ℕ) := max (reloj B k) (k*(2*origen B k+6))

theorem fuerza (p : Atajo H) (a : ventana (H+1) B) (g : 0<k)
    (u : 1<n) (v : En (d+1) ω n) (l : 9*ω≤(k:ℚ)) (b : umbral B k≤d) :
    ∃e<reloj B k,∃j≤H,Cita n e j := by
  obtain ⟨r,f⟩ := max_le_iff.mp b
  obtain ⟨e,t,o,c,w⟩ := intacta a v l (r.trans (Nat.le_succ _))
  obtain ⟨x,_,m⟩ := hay (d+1)
  have z := v.2
  rw [cumbre m] at z
  have h : 2^origen B k<n :=
    todos u g v.1 m (by linarith only [z,l]) (le_max_left ..) f
  have y : borde (reloj B k)<n := lt_of_le_of_lt (le_max_right ..)
    ((Nat.lt_two_pow_self (n:=origen B k)).trans h)
  refine ⟨e,o,llega_real p t c w o.le y ?_⟩
  intro i s
  exact v.1 i (by unfold reloj at r;omega)

theorem plazo (p : Atajo H) (g : 0<k) :
    ∃D M,∀d, M≤d → ∀n,1<n → ∀ω,9*ω≤(k:ℚ) →
      En (d+1) ω n → Dentro n D H := by
  obtain ⟨B,_,a⟩ := registros (H+1)
  refine ⟨reloj B k,umbral B k,fun d b n u ω l v=>?_⟩
  obtain ⟨e,o,r⟩ := fuerza p a g u v l b
  exact ⟨e,o.le,r⟩

end CodexBAvocetasUnPlazoUniformeSiFallaElCertificado
#print axioms CodexBAvocetasUnPlazoUniformeSiFallaElCertificado.fuerza
#print axioms CodexBAvocetasUnPlazoUniformeSiFallaElCertificado.plazo
