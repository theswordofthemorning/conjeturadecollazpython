import CodexBAvocetasLosDosEnterosQueDanElMaximoDeCadaLargo

/- Codex B · R1756 · Avocetas. Un solo recorrido del origen y otro de la guía. -/
namespace CodexBAvocetasComprobarLaPerdidaSinEnumerarLosOrigenesDeLaGuia
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad ultimo)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (coste)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite siguiente Ras)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay domina_coste)
open CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra (total gasto avanza)
open CodexBAvocetasElSaldoYElPresupuestoDeLasAperturas (cargo)
open CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores (pierde)
open CodexBAvocetasLeerElPrimerCruceYLaVisitaEnUnSoloRecorrido (mirar correcto)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasLeerLaGuiaYLlevarElCosteConPotenciasEnteras (paso_guia impar potencia nuevo sube cobro)
open CodexBAvocetasElBitSiguienteDeCadaRepresentante (Nodo estado rama bit)
open CodexBAvocetasUnaDeLasDosRamasConservaAlEnteroEstudiado (avanza_nodo inicial)
open CodexBAvocetasUnaListaCalculableParaCadaAlturaYCadaPresupuesto (Vivo lee lista hasta conserva)
open CodexBAvocetasUnPrefijoSoloControlaTodosLosLargosPosteriores (Menor Cerrada todas)
open CodexBAvocetasLosDosEnterosQueDanElMaximoDeCadaLargo (guia posicion ganador maximo)

def medida (i y : ℕ) : ℚ :=
  let r := mirar y i
  ((2^i*r.1-3^r.2.1*y:ℕ):ℚ)/(3^r.2.1:ℕ)

def delta (d y : ℕ) : ℚ := ganador d-medida (d+2) y

theorem cierta (h : Extrema (d+1) x) :
    delta d y=coste (d+2) x-coste (d+2) y := by
  obtain ⟨p,q,_⟩ := correcto (d+2) y
  simp only [delta,maximo h,medida,p,q,identidad,Nat.add_sub_cancel_left,coste,Nat.cast_pow,
    Nat.cast_ofNat]

def juicio (b : Bool) (ω : ℚ) (d y : ℕ) :=
  (mirar y (d+2)).2.2 && if b then decide (delta d y≤ω) else decide (delta d y<ω)

def Condicion (b : Bool) (ω : ℚ) (d y : ℕ) :=
  if b then Cerrada d y ω else Menor d y ω

theorem equivalente (b : Bool) (ω : ℚ) (d y : ℕ) :
    juicio b ω d y=true ↔ Condicion b ω d y := by
  obtain ⟨x,_,h⟩ := hay (d+1)
  cases b <;> simp only [juicio,Condicion,Bool.false_eq_true,ite_false,ite_true,
    Bool.and_eq_true,decide_eq_true_eq,(correcto ..).2.2,Menor,Cerrada]
  · constructor
    · exact fun ⟨t,v⟩=>⟨t,x,h,by rwa [←cierta h]⟩
    exact fun ⟨t,z,u,v⟩=>⟨t,by rwa [cierta u]⟩
  constructor
  · exact fun ⟨t,v⟩=>⟨t,x,h,by rwa [←cierta h]⟩
  exact fun ⟨t,z,u,v⟩=>⟨t,by rwa [cierta u]⟩

theorem relaja {b : Bool} (h : Condicion b ω d y) : Cerrada d y ω := by
  cases b
  · exact CodexBAvocetasUnPrefijoSoloControlaTodosLosLargosPosteriores.amplia h
  exact h

end CodexBAvocetasComprobarLaPerdidaSinEnumerarLosOrigenesDeLaGuia
#print axioms CodexBAvocetasComprobarLaPerdidaSinEnumerarLosOrigenesDeLaGuia.cierta
#print axioms CodexBAvocetasComprobarLaPerdidaSinEnumerarLosOrigenesDeLaGuia.equivalente
#print axioms CodexBAvocetasComprobarLaPerdidaSinEnumerarLosOrigenesDeLaGuia.relaja
