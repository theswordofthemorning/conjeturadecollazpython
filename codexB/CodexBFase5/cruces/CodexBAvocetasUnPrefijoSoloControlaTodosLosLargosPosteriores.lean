import CodexBAvocetasUnaListaCalculableParaCadaAlturaYCadaPresupuesto

/- Codex B · R1754 · Avocetas. Si la pérdida es pequeña a cualquier largo posterior, al origen ya lo contiene la lista del largo fijado y del presupuesto indicado. -/
namespace CodexBAvocetasUnPrefijoSoloControlaTodosLosLargosPosteriores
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

def Menor (d y : ℕ) (ω : ℚ) :=
  Previa (d+2) y ∧ ∃x,Extrema (d+1) x ∧ coste (d+2) x-coste (d+2) y<ω

def Cerrada (d y : ℕ) (ω : ℚ) :=
  Previa (d+2) y ∧ ∃x,Extrema (d+1) x ∧ coste (d+2) x-coste (d+2) y≤ω

theorem amplia (h : Menor d y ω) : Cerrada d y ω := by
  obtain ⟨p,x,t,v⟩ := h
  exact ⟨p,x,t,v.le⟩

theorem todas (p : y≤M) (w : M<2^H) (l : H≤d)
    (t : 18*ω≤(K:ℚ)+1) (e : Cerrada d y ω) : y∈lista M K H := by
  obtain ⟨v,x,h,b⟩ := e
  have g : total d x y≤K := by
    by_contra! u
    linarith only [b,t,pierde h v u]
  exact conserva p (p.trans_lt w) (show Ras H x from fun i q=>h.1 i (by omega))
    (fun i q=>v i (by omega)) ((hasta l ..).trans g)

end CodexBAvocetasUnPrefijoSoloControlaTodosLosLargosPosteriores
#print axioms CodexBAvocetasUnPrefijoSoloControlaTodosLosLargosPosteriores.amplia
#print axioms CodexBAvocetasUnPrefijoSoloControlaTodosLosLargosPosteriores.todas
