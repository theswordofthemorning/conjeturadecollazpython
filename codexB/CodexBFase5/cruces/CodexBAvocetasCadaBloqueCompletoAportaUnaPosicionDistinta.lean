import CodexBAvocetasEnCadaPosicionDeFaseBajaSePuedeHacerUnCambio

/- Codex B · R1723 · Avocetas. Si el plazo óptimo es B, los primeros d sitios dan al menos el cociente entero de d entre B posiciones de precio bajo. -/
namespace CodexBAvocetasCadaBloqueCompletoAportaUnaPosicionDistinta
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

theorem cuenta_bloques (d : ℕ) (t : 0<B) (h : ∀n,∃i,n≤ i ∧ i<n+B ∧ fase i≤β) :
    d/B≤(lugares d β).card := by
  rw [←card_range (d/B)]
  refine card_le_card_of_surjOn (fun i=>i/B) ?_
  intro j u
  have l := mem_range.mp u
  have e : j*B+B≤d := by
    rw [←Nat.succ_mul]
    exact (Nat.le_div_iff_mul_le t).mp l
  obtain ⟨i,r,q,p⟩ := h (j*B)
  refine ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),p⟩,?_⟩
  change i/B=j
  apply le_antisymm
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul t).mpr (by rw [Nat.succ_mul];exact q))
  exact (Nat.le_div_iff_mul_le t).mpr r

theorem cuenta_lugares (d : ℕ) (t : Intervalo (1/3) β)
    (z : Ancho (1/3) β a r b s) :
    d/techo (1/3) β a r b s≤(lugares d β).card := by
  obtain ⟨i,_,l,_⟩ := por_debajo t z 0
  apply cuenta_bloques d (by omega)
  intro n
  obtain ⟨j,p,q,v⟩ := por_debajo t z n
  exact ⟨j,p,q,v.2⟩

end CodexBAvocetasCadaBloqueCompletoAportaUnaPosicionDistinta
#print axioms CodexBAvocetasCadaBloqueCompletoAportaUnaPosicionDistinta.cuenta_bloques
#print axioms CodexBAvocetasCadaBloqueCompletoAportaUnaPosicionDistinta.cuenta_lugares
