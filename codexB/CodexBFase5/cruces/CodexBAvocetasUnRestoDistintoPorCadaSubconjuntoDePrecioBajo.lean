import CodexBAvocetasDosCortesConLaMismaCotaSuperior

/- Codex B · R1725 · Avocetas. Todos los subconjuntos de s pausas de precio individual acotado por β entre tres aportan restos distintos a la franja abierta. -/
namespace CodexBAvocetasUnRestoDistintoPorCadaSubconjuntoDePrecioBajo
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
open CodexBAvocetasDosCortesConLaMismaCotaSuperior (abierta cerrada sube cota_alta)

noncomputable def elige (d : ℕ) (S : Finset ℕ) : ℕ := by
  classical
  exact if h : Admisible d S then Classical.choose (crea h) else 0

theorem ficha (h : Admisible d S) : elige d S<2^(d+2) ∧ Cambios d S (elige d S) := by
  unfold elige
  rw [dite_eq_left h]
  exact Classical.choose_spec (crea h)

theorem cuenta_subconjuntos (h : Extrema (d+1) x) (u : β≤1/2) (l : (s:ℚ)*β/3<ω) :
    (lugares d β).card.choose s≤(abierta d x ω).card := by
  classical
  rw [←card_powersetCard]
  refine card_le_card_of_injOn (elige d) ?_ ?_
  · intro S t
    obtain ⟨p,q⟩ := mem_powersetCard.mp t
    have f := elegible u p
    obtain ⟨a,g⟩ := ficha f
    refine mem_filter.mpr ⟨mem_range.mpr a,previa g,?_⟩
    rw [aditiva h f g]
    exact (cota_suma p).trans_lt (by rw [q];exact l)
  intro S t U v e
  have f := elegible u (mem_powersetCard.mp t).1
  have g := elegible u (mem_powersetCard.mp v).1
  exact identifica f (ficha f).2 g (show Cambios d U (elige d S) by rw [e];exact (ficha g).2)

theorem inferior (h : Extrema (d+1) x) (u : β≤1/2) (l : (s:ℚ)*β/3<ω)
    (t : Intervalo (1/3) β) (z : Ancho (1/3) β a r b p) :
    (d/techo (1/3) β a r b p).choose s≤(abierta d x ω).card :=
  le_trans (Nat.choose_le_choose s (cuenta_lugares d t z)) (cuenta_subconjuntos h u l)

end CodexBAvocetasUnRestoDistintoPorCadaSubconjuntoDePrecioBajo
#print axioms CodexBAvocetasUnRestoDistintoPorCadaSubconjuntoDePrecioBajo.ficha
#print axioms CodexBAvocetasUnRestoDistintoPorCadaSubconjuntoDePrecioBajo.cuenta_subconjuntos
#print axioms CodexBAvocetasUnRestoDistintoPorCadaSubconjuntoDePrecioBajo.inferior
