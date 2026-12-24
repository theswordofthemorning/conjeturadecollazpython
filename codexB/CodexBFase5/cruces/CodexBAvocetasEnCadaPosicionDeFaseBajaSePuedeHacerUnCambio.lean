import CodexBAvocetasElPrecioDeVariosCambiosEsLaSumaDeSusPrecios

/- Codex B · R1722 · Avocetas. Una fase a lo sumo igual a un medio da una pausa y acota la pérdida de cada uno de los cambios elegidos. -/
namespace CodexBAvocetasEnCadaPosicionDeFaseBajaSePuedeHacerUnCambio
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

def lugares (d : ℕ) (β : ℚ) := (range d).filter fun i=>fase i≤β

theorem pausa_corta (t : fase i≤1/2) : Pausa i := by
  rw [fase,factor,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,←pow_succ] at t
  have f : 2^(i+1)≤3^minimo i := by exact_mod_cast t
  exact le_antisymm (Nat.clog_le_of_le_pow f) (siguiente i).1

theorem elegible (u : β≤1/2) (h : S⊆lugares d β) : Admisible d S := by
  intro i t
  obtain ⟨l,e⟩ := mem_filter.mp (h t)
  exact ⟨mem_range.mp l,pausa_corta (e.trans u)⟩

theorem cota_suma (h : S⊆lugares d β) :
    (∑i ∈ S,fase i/3)≤(S.card:ℚ)*β/3 := by
  rw [mul_div_assoc]
  have f : (∑i ∈ S,fase i/3)≤∑_i ∈ S,β/3 :=
    sum_le_sum fun _ v=>div_le_div_of_nonneg_right (mem_filter.mp (h v)).2 (by norm_num)
  simpa only [sum_const,nsmul_eq_mul] using f

end CodexBAvocetasEnCadaPosicionDeFaseBajaSePuedeHacerUnCambio
#print axioms CodexBAvocetasEnCadaPosicionDeFaseBajaSePuedeHacerUnCambio.pausa_corta
#print axioms CodexBAvocetasEnCadaPosicionDeFaseBajaSePuedeHacerUnCambio.elegible
#print axioms CodexBAvocetasEnCadaPosicionDeFaseBajaSePuedeHacerUnCambio.cota_suma
