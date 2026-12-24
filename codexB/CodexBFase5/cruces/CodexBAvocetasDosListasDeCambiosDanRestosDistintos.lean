import CodexBAvocetasCambiarCualquierConjuntoDePausasInteriores

/- Codex B · R1720 · Avocetas. Cada conjunto admisible da un único resto de prefijos firmes y se recupera a partir de sus pesos. -/
namespace CodexBAvocetasDosListasDeCambiosDanRestosDistintos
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
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase rango)
open CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno (Intervalo Dentro Ancho superior)
open CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza (techo)
open CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque (por_debajo exacto)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {S U : Finset ℕ} {α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasCambiarCualquierConjuntoDePausasInteriores (Admisible marca perfil desplaza posible)

def Cambios (d : ℕ) (S : Finset ℕ) (y : ℕ) := ∀i≤d+2,peso i y=perfil d S i

theorem crea (h : Admisible d S) : ∃y<2^(d+2),Cambios d S y :=
  realiza (posible h)

theorem unico (h : Cambios d S y) (v : Cambios d S z) : y≡z [MOD 2^(d+2)] :=
  decide_pesos.mpr fun i l=>(h i l).trans (v i l).symm

theorem previa (h : Cambios d S y) : Previa (d+2) y := by
  intro i t
  rw [h i t.le,perfil,ite_eq_left (by omega)]
  exact (piso i).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem identifica (h : Admisible d S) (p : Cambios d S y)
    (g : Admisible d U) (q : Cambios d U y) : S=U := by
  ext i
  by_cases l : i<d
  · have f := (p (i+1) (by omega)).symm.trans (q (i+1) (by omega))
    simp only [perfil,ite_eq_left (show i+1≤d+1 by omega),marca,add_right_inj] at f
    by_cases t : i∈S <;> by_cases v : i∈U <;> simp [t,v] at f ⊢
  exact iff_of_false (fun t=>l (h i t).1) (fun t=>l (g i t).1)

end CodexBAvocetasDosListasDeCambiosDanRestosDistintos
#print axioms CodexBAvocetasDosListasDeCambiosDanRestosDistintos.crea
#print axioms CodexBAvocetasDosListasDeCambiosDanRestosDistintos.unico
#print axioms CodexBAvocetasDosListasDeCambiosDanRestosDistintos.previa
#print axioms CodexBAvocetasDosListasDeCambiosDanRestosDistintos.identifica
