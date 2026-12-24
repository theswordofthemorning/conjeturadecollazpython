import CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa

/- Codex B · R1887 · Avocetas. Si la rama inversa admite un rival en H, cualquier ventana de H más uno con pesos mínimos que acabe sobre las primeras fases obliga a ganar por pendiente. -/
namespace CodexBAvocetasUnAtajoDeLaRamaInversaObligaAUnEncuentro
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

theorem supera (v : Opcion (iterar d n) 0 k x) (b : k≤L)
    (h : Record L d) (a : peso d n=minimo d) :
    2^k*3^peso d n<2^d*3^peso k x := by
  have t := CodexBAvocetasElPrimerRivalDelPropioDestino.positiva v
  have u := h k t b
  rw [fase,fase,factor,factor,div_lt_div_iff₀ (by positivity) (by positivity)] at u
  have y : 2^k*3^minimo d<2^d*3^minimo k := by exact_mod_cast u
  have p := minimo_le.mpr (estricta v).le
  rw [a]
  exact y.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) p))

theorem gana (v : Atajo H) (t : H+1≤d) (p : Record (H+1) d)
    (h : Guia (H+1) d n) : ∃k≤H,∃x,iterar k x=iterar d n ∧
    2^k*3^peso d n<2^d*3^peso k x := by
  obtain ⟨k,u,x,a⟩ := v _ (extremo t p h)
  have s : Opcion (iterar d n) 0 k x := a
  refine ⟨k,u,x,by simpa only [iterar] using s.1,supera s (by omega : k≤H+1) p ?_⟩
  exact h 0 (Nat.zero_le _)

theorem llega_real (v : Atajo H) (t : H+1≤d) (p : Record (H+1) d)
    (h : Guia (H+1) d n) (b : d≤D) (l : borde D<n) (a : Previa d n) :
    ∃k≤H,Cita n d k := by
  obtain ⟨k,u,x,e,z⟩ := gana v t p h
  refine ⟨k,u,x,?_,e⟩
  by_contra! m
  exact z.not_ge (CodexBAvocetasUnaLlegadaDeCadaLadoDelOrigen.orden l b (by omega) a le_rfl m e)

end CodexBAvocetasUnAtajoDeLaRamaInversaObligaAUnEncuentro
#print axioms CodexBAvocetasUnAtajoDeLaRamaInversaObligaAUnEncuentro.supera
#print axioms CodexBAvocetasUnAtajoDeLaRamaInversaObligaAUnEncuentro.gana
#print axioms CodexBAvocetasUnAtajoDeLaRamaInversaObligaAUnEncuentro.llega_real
