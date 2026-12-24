import CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita

/- Codex B · R1892 · Avocetas. Una reunión por comparación en una fecha anterior se prolonga sin cambiar la diferencia de los relojes. Hay fechas récord arbitrariamente altas. -/
namespace CodexBAvocetasLlevarUnaReunionHastaLaProximaFaseRecord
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

theorem nuevo (B : ℕ) : ∃d,B<d ∧ Record (d-1) d := by
  classical
  obtain ⟨L,_,h⟩ := registros B
  have v : ∃d,B<d ∧ Record B d := by
    obtain ⟨d,t,_,w⟩ := h 1
    exact ⟨d,by omega,w⟩
  obtain ⟨a,p⟩ := Nat.find_spec v
  refine ⟨_,a,fun i u l=>?_⟩
  by_cases e : i≤B
  · exact p i u e
  by_contra! q
  have t : i<Nat.find v := by omega
  exact Nat.find_min v t ⟨by omega,fun j r z=>(p j r z).trans_le q⟩

theorem mayor (t : 0<d) (h : Ras d n) : 2^d<3^peso d n := by
  rw [h _ le_rfl]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
  exact (piso _).lt_of_ne (distinta i _)

theorem arrastra (a : Opcion n d k x) (s : ℕ) : Opcion n (d+s) (k+s) x := by
  obtain ⟨e,v⟩ := a
  refine ⟨by rw [sumar,sumar,e],?_⟩
  let f := 2^s*3^peso s (iterar d n)
  have p : 0<f := by unfold f;positivity
  have b : 2^(k+s)*3^peso (d+s) n=2^k*3^peso d n*f := by
    rw [suma,pow_add,pow_add];unfold f;ring
  have c : 2^(d+s)*3^peso (k+s) x=2^d*3^peso k x*f := by
    rw [suma,e,pow_add,pow_add];unfold f;ring
  rw [b,c]
  exact v.imp (fun t=>Nat.mul_lt_mul_of_pos_right t p) (fun ⟨g,z⟩=>⟨by rw [g],z⟩)

theorem propaga (a : Busca n d K) (s : ℕ) : Busca n (d+s) (K+s) := by
  obtain ⟨k,t,x,v⟩ := a
  exact ⟨k+s,by omega,x,arrastra v s⟩

end CodexBAvocetasLlevarUnaReunionHastaLaProximaFaseRecord
#print axioms CodexBAvocetasLlevarUnaReunionHastaLaProximaFaseRecord.nuevo
#print axioms CodexBAvocetasLlevarUnaReunionHastaLaProximaFaseRecord.mayor
#print axioms CodexBAvocetasLlevarUnaReunionHastaLaProximaFaseRecord.arrastra
#print axioms CodexBAvocetasLlevarUnaReunionHastaLaProximaFaseRecord.propaga
