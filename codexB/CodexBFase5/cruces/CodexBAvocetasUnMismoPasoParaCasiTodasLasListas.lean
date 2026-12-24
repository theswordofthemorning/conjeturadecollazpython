import CodexBAvocetasLosIniciosDescartadosPorUnaListaDeSaltos

/- Codex B · R1586 · Avocetas. Para dar dos elevado a b saltos y perder como máximo una fracción dos elevado a menos C de los inicios, basta la precisión b más C más dos. -/
namespace CodexBAvocetasUnMismoPasoParaCasiTodasLasListas
open Salidas (T iterar sumar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo (Decide Lista hay_lista sirve necesaria)
open CodexBAvocetasDosExtremosDeUnaListaQueSeRepite (Anclas Fila exige)
open CodexBAvocetasUnaSolaCopiaPermiteDecidirLaRepeticion (Repite)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo anterior)
open CodexBAvocetasUnCortePosteriorQueSirveSiempre (plazo)
open CodexBAvocetasElCosteDeRetirarElPlazo (factor)
open CodexBAvocetasUnaDensidadPositivaCalculablePorFecha (inicial)
open CodexBAvocetasUnSoloConjuntoDeExcepcionesParaLosDosRelojes (malos cuantos buenos)
open CodexBAvocetasLaListaCompletaYElCuadroCalculable (lista exacta igual cuadro contiene completa traslada)
open CodexBAvocetasUnaTablaPeriodicaParaLasDosFechas (periodo limite tabla modulo positiva acierta precisa)
open CodexBAvocetasLaLeyDeLaListaCompletaDeEncuentros (ajuste aproxima ley uniforme error)
open Finset Filter Topology
open CodexBPeriodicas (cuenta)
open CodexBDatosPeriodicos (Tabla dif Ajuste Aproximable)
open CodexBMediaComun (media)
open CodexBLeyDeUnaTabla (freq dato)
open CodexBLeyUniformeDatos (Ley existe margen unidad absoluta)
open scoped Classical
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
variable {P : Finset ℕ} {I J : Finset (ℕ × ℕ)}
variable {δ : (Finset (ℕ × ℕ) → Prop) → ℝ} {ε μ : ℝ}
variable {X Y Z₀ : Finset (ℕ × ℕ) → Prop} {F : Finset (Finset (ℕ × ℕ))}
open CodexBAvocetasLaProbabilidadDeUnaListaFueraDeUnCatalogo (catalogo fuera junta)
open CodexBAvocetasUnaListaConDensidadPositiva (masa alguna)
open CodexBAvocetasLasListasQueEmpiezanTarde (Tardia grande)
open CodexBAvocetasLosIniciosDescartadosPorUnaListaDeSaltos (fallos suma bien conserva)
open CodexBAvocetasUnaTablaPeriodicaParaTodosLosTiempos (minimo escala)
open CodexBAvocetasUnCorteExplicitoParaCualquierPrecision (corte)
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis)
open CodexBAvocetasElDescensoYLaHoraDelPrimerSocio (eje)

def precision (b C : ℕ) := b+C+2

theorem lugar (l : limite (precision b C)≤N) : periodo (precision b C)*2^b≤N := by
  apply le_trans _ l
  rw [mul_comm,limite,minimo,periodo]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (by unfold precision;omega))

theorem presupuesto (l : limite (precision b C)≤N) :
    2^C*(fallos (precision b C) (2^b) N).card≤N := by
  have t := suma (L:=2^b) (N:=N) (l.trans (by omega))
  have h : 2^b+1≤2^(b+1) := by
    have a : 0<2^b := by positivity
    rw [pow_succ]
    omega
  have x : 2^(b+1)*(2*N)=2^(b+2)*N := by rw [pow_succ 2 (b+1),mul_assoc]
  have u := t.trans ((Nat.mul_le_mul_right _ h).trans_eq x)
  have e : 2^(precision b C)=2^(b+2)*2^C := by
    rw [←pow_add,show precision b C=b+2+C by unfold precision;omega]
  rw [e,mul_assoc] at u
  exact Nat.le_of_mul_le_mul_left u (by positivity)

theorem expresion (b C : ℕ) :
    periodo (precision b C)=6^(64*(2*(b+C)+27)) := by
  rw [periodo,escala,seis]
  congr 1

end CodexBAvocetasUnMismoPasoParaCasiTodasLasListas
#print axioms CodexBAvocetasUnMismoPasoParaCasiTodasLasListas.lugar
#print axioms CodexBAvocetasUnMismoPasoParaCasiTodasLasListas.presupuesto
#print axioms CodexBAvocetasUnMismoPasoParaCasiTodasLasListas.expresion
