import CodexBAvocetasCadaBloqueCompletoAportaUnaPosicionDistinta

/- Codex B · R1724 · Avocetas. Se incluyen las pérdidas estrictamente menores o a lo sumo iguales al umbral. El mismo techo sirve para ambas convenciones. -/
namespace CodexBAvocetasDosCortesConLaMismaCotaSuperior
open Salidas (T iterar)
open Reinicios (peso)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa)
open CodexBAvocetasElRitmoDeLasSegundasClases (no_juntas uno)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (Posible realiza decide_pesos)
open CodexBAvocetasLaPerdidaExactaDeUnCambio (diferencia salto todas)
open CodexBAvocetasCuantasPalabrasPuedenGastarComoMaximoK (opciones)
open CodexBAvocetasCuantasClasesHayAUnaDistanciaFijaDelMaximo (economicas frontera)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor rango)
open CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno (Intervalo Dentro Ancho superior)
open CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza (techo)
open CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque (por_debajo exacto)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {S U : Finset ℕ} {α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasCambiarCualquierConjuntoDePausasInteriores (Admisible marca perfil desplaza posible)
open CodexBAvocetasDosListasDeCambiosDanRestosDistintos (Cambios crea previa identifica)
open CodexBAvocetasElPrecioDeVariosCambiosEsLaSumaDeSusPrecios (por_marca ultima aditiva)
open CodexBAvocetasEnCadaPosicionDeFaseBajaSePuedeHacerUnCambio (lugares pausa_corta elegible cota_suma)
open CodexBAvocetasCadaBloqueCompletoAportaUnaPosicionDistinta (cuenta_bloques cuenta_lugares)

noncomputable def abierta (d x : ℕ) (ω : ℚ) : Finset ℕ := by
  classical
  exact (range (2^(d+2))).filter fun y=>Previa (d+2) y ∧ coste (d+2) x-coste (d+2) y<ω

noncomputable def cerrada (d x : ℕ) (ω : ℚ) : Finset ℕ := by
  classical
  exact (range (2^(d+2))).filter fun y=>Previa (d+2) y ∧ coste (d+2) x-coste (d+2) y≤ω

theorem sube (d x : ℕ) (ω : ℚ) : abierta d x ω⊆cerrada d x ω := by
  classical
  intro i t
  obtain ⟨l,p,u⟩ := mem_filter.mp t
  exact mem_filter.mpr ⟨l,p,u.le⟩

theorem cota_alta (h : Extrema (d+1) x) (l : 9*ω≤(s:ℚ)+1) :
    (cerrada d x ω).card≤opciones (d-minimo d) (2*s+1)*4 := by
  classical
  refine le_trans (card_le_card ?_) (frontera h (2*s+1))
  intro i t
  obtain ⟨a,p,u⟩ := mem_filter.mp t
  refine mem_filter.mpr ⟨a,p,?_⟩
  push_cast
  linarith only [u,l]

end CodexBAvocetasDosCortesConLaMismaCotaSuperior
#print axioms CodexBAvocetasDosCortesConLaMismaCotaSuperior.sube
#print axioms CodexBAvocetasDosCortesConLaMismaCotaSuperior.cota_alta
