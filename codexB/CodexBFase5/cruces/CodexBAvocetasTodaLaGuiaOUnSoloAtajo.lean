import CodexBAvocetasUnPrimerRivalDeLaGuiaNoPuedeEmpatarElReloj

/- Codex B · R1896 · Avocetas. Sin atajo todas las copias suficientemente altas de la guía carecen de reunión en su fecha con un reloj rival a lo sumo igual. Un solo adelanto invierte el resultado. -/
namespace CodexBAvocetasTodaLaGuiaOUnSoloAtajo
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
open CodexBAvocetasUnAdelantoDeLaGuiaValeParaTodasSusCopias (misma_lectura guias adelanta al_menos antes)
open CodexBAvocetasElAtajoEquivaleAGanarAntesEnLaGuia (arriba replica ocasion equivalente)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (domina)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (exacto)
open CodexBAvocetasUnPrimerRivalDeLaGuiaNoPuedeEmpatarElReloj (firme coste_menor igualdad)

open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (Realiza fijo)
open CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen (cerrada)

def Libre := ∀d n,Ras d n → ¬Busca n d d

theorem libre : SinAtajo ↔ Libre := by
  rw [alternativas,equivalente]
  constructor
  · intro p d n h t
    obtain ⟨k,l,x,m⟩ := existe_inicial t
    rcases l.eq_or_lt with rfl|r
    · exact igualdad h m
    exact p ⟨n,d,k,h,r,x,m.1⟩
  rintro v ⟨n,d,k,h,r,t⟩
  exact v d n h ⟨k,r.le,t⟩

theorem negar (p : Libre) (h : Ras d n) (a : k≤d) : ¬Mejor n d k :=
  fun t=>p d n h ⟨k,a,t⟩

theorem real_grande (p : SinAtajo) (h : Ras d n) (a : borde d<n) :
    ¬Realiza n d d := by
  rw [fijo (cerrada a le_rfl n le_rfl) le_rfl le_rfl (Or.inr (by omega))]
  exact libre.mp p d n h

theorem toda_copia (p : ConAtajo) :
    ∃d k,k<d ∧ ∀n,Ras d n → borde d<n → Realiza n d k := by
  obtain ⟨n,d,k,h,r,t⟩ := equivalente.mp p
  refine ⟨d,k,r,fun m v l=>?_⟩
  have a : Previa d m := by
    intro i q
    rw [v _ q.le]
    exact piso i
  rw [fijo (cerrada l le_rfl m le_rfl) le_rfl r.le (Or.inl a)]
  exact (guias h v le_rfl r.le).mp ⟨k,le_rfl,t⟩

end CodexBAvocetasTodaLaGuiaOUnSoloAtajo
#print axioms CodexBAvocetasTodaLaGuiaOUnSoloAtajo.libre
#print axioms CodexBAvocetasTodaLaGuiaOUnSoloAtajo.negar
#print axioms CodexBAvocetasTodaLaGuiaOUnSoloAtajo.real_grande
#print axioms CodexBAvocetasTodaLaGuiaOUnSoloAtajo.toda_copia
