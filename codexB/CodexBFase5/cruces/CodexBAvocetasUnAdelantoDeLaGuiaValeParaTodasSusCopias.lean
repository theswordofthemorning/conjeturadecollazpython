import CodexBAvocetasLlevarUnaReunionHastaLaProximaFaseRecord

/- Codex B · R1893 · Avocetas. La pregunta de si alguien gana antes por pendiente tiene la misma respuesta en todas las copias de la guía. Si gana, adelanta dos pasos o más. -/
namespace CodexBAvocetasUnAdelantoDeLaGuiaValeParaTodasSusCopias
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente Ras limite)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto (En)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (mismo_resto)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana decide_rectangulo)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasElPeriodoReducidoDeLosDosRelojes (paso fecha)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa inferior compatible)
open CodexBAvocetasSiLlegaAntesSeLeeLaDiferenciaMasUno (peso_temprano)
open CodexBAvocetasUnCambioEnElUltimoDigitoObligaAlPeriodo (Repite multiplo)
open CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores (Comun)
open CodexBAvocetasCuandoLaUltimaFechaPuedeSerUnDescenso (mejor_cero)
open CodexBAvocetasLaFormulaCompletaDelPeriodoDeLosDosRelojes (periodo minimo_periodo)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (Extremo)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (Dura Atajo divide)
open CodexBAvocetasUnaSolaFronteraParaLaPruebaInversa (baja sube incompatibles resultado)
open CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa (Record Guia extremo)
open CodexBAvocetasUnAtajoDeLaRamaInversaObligaAUnEncuentro (gana)
open CodexBAvocetasTodaLaRamaPuedeLeerseEnUnaVentanaAcotada (registros)
open CodexBAvocetasUnPlazoUniformeSiFallaElCertificado (plazo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {α β γ θ ω : ℚ}
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (Exactos Plazos SinAtajo ConAtajo bifurca alternativas consecuencia)
open CodexBAvocetasLlevarUnaReunionHastaLaProximaFaseRecord (nuevo mayor arrastra propaga)

theorem misma_lectura (l : K≤d) (t : x≡y [MOD 2^d]) :
    Busca x d K ↔ Busca y d K := by
  have r (n : ℕ) : Busca n d K ↔ Busca (n%2^d) d K := by
    have v := fecha (n:=n%2^d) (K:=K) (g:=0) (D:=d) (d:=d)
      le_rfl l (n/2^d)
    have e : paso d 0=2^d := by rw [paso,show CodexBAvocetasSoloCuentanLosTritosDelRetraso.tritos 0=0 by decide,pow_zero,mul_one]
    rwa [e,Nat.mod_add_div] at v
  exact (r x).trans (by rw [show x%2^d=y%2^d from t];exact (r y).symm)

theorem guias (h : Ras d n) (v : Ras D m) (a : d≤D) (l : K≤d) :
    Busca n d K ↔ Busca m d K :=
  misma_lectura l (mismo_resto fun i t=>(h i t).trans (v i (t.trans a)).symm)

def adelanta := ∃n d k,Ras d n ∧ k<d ∧ Mejor n d k

theorem al_menos (h : Ras d n) (m : Inicial n d k x) (l : k<d) :
    0<k ∧ k+2≤d := by
  have p : 0<k := by
    by_contra! s
    have b : Mejor n d 0 := by
      rw [show (0:ℕ)=k by omega]
      exact ⟨x,m.1⟩
    exact (mayor (by omega) h).not_ge ((mejor_cero ..).mp b).le
  refine ⟨p,?_⟩
  by_contra! z
  have t := (peso_temprano m p l).1
  rw [show d-k+1=2 by omega] at t
  exact (show ¬Activa 2 by unfold Activa;decide +kernel) t

theorem antes (t : adelanta) : ∃n d k,Ras d n ∧ 0<k ∧ k+2≤d ∧ Busca n d k := by
  obtain ⟨n,d,k,h,l,a⟩ := t
  obtain ⟨j,u,x,p⟩ := existe_inicial (show Busca n d k from ⟨k,le_rfl,a⟩)
  obtain ⟨v,z⟩ := al_menos h p (by omega)
  exact ⟨n,d,j,h,v,z,j,le_rfl,x,p.1⟩

end CodexBAvocetasUnAdelantoDeLaGuiaValeParaTodasSusCopias
#print axioms CodexBAvocetasUnAdelantoDeLaGuiaValeParaTodasSusCopias.misma_lectura
#print axioms CodexBAvocetasUnAdelantoDeLaGuiaValeParaTodasSusCopias.guias
#print axioms CodexBAvocetasUnAdelantoDeLaGuiaValeParaTodasSusCopias.al_menos
#print axioms CodexBAvocetasUnAdelantoDeLaGuiaValeParaTodasSusCopias.antes
