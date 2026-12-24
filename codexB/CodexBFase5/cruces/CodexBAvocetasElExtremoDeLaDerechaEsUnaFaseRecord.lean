import CodexBAvocetasUnaPruebaPorBitsDeLaAusenciaDeAtajo

/- Codex B · R1899 · Avocetas. Dos fracciones consecutivas que encierran la razón de logaritmos certifican una fase estrictamente más alta que todas las fases positivas anteriores. -/
namespace CodexBAvocetasElExtremoDeLaDerechaEsUnaFaseRecord
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasDosFraccionesConsecutivas (Par)
open CodexBAvocetasRestarLosDosExtremos (resta_der)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa bit distinta)
open CodexBAvocetasElRitmoDeLasSegundasClases (no_juntas separadas)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase veces positiva)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen (Seguro anterior hasta_aqui completo)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (Realiza fijo)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (Extremo)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (Dura Atajo)
open CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa (Record Guia extremo)
open CodexBAvocetasLlevarUnaReunionHastaLaProximaFaseRecord (mayor propaga)
open CodexBAvocetasUnAdelantoDeLaGuiaValeParaTodasSusCopias (al_menos guias)
open CodexBAvocetasElAtajoEquivaleAGanarAntesEnLaGuia (arriba)
open CodexBAvocetasUnPrimerRivalDeLaGuiaNoPuedeEmpatarElReloj (igualdad)
open CodexBAvocetasLaHipotesisDeRhinParaElCorte (Rhin)
open CodexBAvocetasMedirUnaPerdidaPorElInteriorYPorElUltimoPaso (franja)
open CodexBAvocetasLosDosQuintosDecidenElSegundoDesvio (respuesta)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {α β γ θ ω : ℚ}

theorem superior (l : 2^b<3^s) : factor b s≤fase b := by
  have h : minimo b≤s := minimo_le.mpr l.le
  rw [fase,factor,factor]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) h)

theorem separa (h : Par a r b s) (l : i<b) (g : 2^i<3^v) :
    ∃A B,0<B ∧ factor i v*factor a r^B=factor b s^(A+1) := by
  obtain ⟨A,B,c,e⟩ := resta_der h (by omega : i<a+b) g
  refine ⟨A,B,?_,?_⟩
  · by_contra! z
    rw [show B=0 by omega,mul_zero,add_zero,Nat.mul_succ] at c
    omega
  rw [←veces,←CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos.suma,c,e,veces]

theorem domina (h : Par a r b s) (l : i<b) (g : 2^i<3^v) :
    factor i v<factor b s := by
  obtain ⟨A,B,t,e⟩ := separa h l g
  have y : 1<factor a r := by
    rw [factor,one_lt_div (by positivity)]
    exact_mod_cast h.debajo
  have z : factor b s<1 := by
    rw [factor,div_lt_one (by positivity)]
    exact_mod_cast h.encima
  calc
    _ < factor i v*factor a r^B := lt_mul_of_one_lt_right (positiva ..) (one_lt_pow₀ y t.ne')
    _ = factor b s^(A+1) := e
    _ ≤ factor b s := by
      rw [pow_succ]
      exact mul_le_of_le_one_left (positiva ..).le (pow_le_one₀ (positiva ..).le z.le)

theorem record (h : Par a r b s) : Record (b-1) b := by
  intro i u t
  have l : 2^i<3^minimo i := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
    exact (piso _).lt_of_ne (distinta j _)
  exact (domina h (by omega : i<b) l).trans_le (superior h.encima)

end CodexBAvocetasElExtremoDeLaDerechaEsUnaFaseRecord
#print axioms CodexBAvocetasElExtremoDeLaDerechaEsUnaFaseRecord.superior
#print axioms CodexBAvocetasElExtremoDeLaDerechaEsUnaFaseRecord.separa
#print axioms CodexBAvocetasElExtremoDeLaDerechaEsUnaFaseRecord.domina
#print axioms CodexBAvocetasElExtremoDeLaDerechaEsUnaFaseRecord.record
