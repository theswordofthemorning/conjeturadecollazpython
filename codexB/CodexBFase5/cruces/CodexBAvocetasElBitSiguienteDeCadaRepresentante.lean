import CodexBAvocetasLeerLaGuiaYLlevarElCosteConPotenciasEnteras

/- Codex B · R1751 · Avocetas. Al añadir un bit al resto se actualiza su llegada sumando la potencia de tres correspondiente antes de dar el siguiente paso. -/
namespace CodexBAvocetasElBitSiguienteDeCadaRepresentante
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

structure Nodo where
  dos : ℕ
  guia : ℕ
  resto : ℕ
  visita : ℕ
  tres : ℕ
  fichas : ℕ

def estado (i x y : ℕ) : Nodo :=
  ⟨2^i,3^peso i x,y%2^i,iterar i (y%2^i),3^peso i y,total i x y⟩

def rama (c : Nodo) (b : ℕ) : Nodo :=
  let z := c.visita+c.tres*b
  let w := impar z c.tres
  let r := paso_guia c.dos c.guia
  ⟨2*c.dos,r,c.resto+c.dos*b,T z,w,c.fichas+nuevo c.guia r w⟩

theorem bit (i y : ℕ) : ∃b≤1,y%2^(i+1)=y%2^i+2^i*b := by
  let z := y%2^(i+1)
  have l : z<2^i*2 := by rw [←pow_succ];exact Nat.mod_lt _ (by positivity)
  have t : z%2^i=y%2^i := Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))
  refine ⟨z/2^i,?_,?_⟩
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by rwa [mul_comm]))
  rw [←t]
  exact (Nat.mod_add_div z (2^i)).symm

end CodexBAvocetasElBitSiguienteDeCadaRepresentante
#print axioms CodexBAvocetasElBitSiguienteDeCadaRepresentante.bit
