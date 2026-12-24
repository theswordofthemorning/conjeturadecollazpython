import CodexBAvocetasElSiguienteCrucePosibleDeLaParejaDeCuarentaYCuatro

/- Codex B · R1719 · Avocetas. Cualquier subconjunto de las pausas interiores se puede adelantar a la vez sin perder la validez de la palabra. -/
namespace CodexBAvocetasCambiarCualquierConjuntoDePausasInteriores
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

def Admisible (d : ℕ) (S : Finset ℕ) := ∀i ∈ S,i<d ∧ Pausa i

def marca (S : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if i∈S then 1 else 0

def perfil (d : ℕ) (S : Finset ℕ) (i : ℕ) :=
  if i≤d+1 then minimo i+marca S i else minimo (d+1)+1

theorem activa (h : Admisible d S) (v : marca S i≠0) :
    marca S i=1 ∧ ¬Pausa i := by
  cases i with
  | zero => exact (v rfl).elim
  | succ i =>
    by_cases t : i∈S
    · exact ⟨ite_eq_left t,no_juntas (h i t).2⟩
    exact (v (ite_eq_right t)).elim

theorem desplaza (h : Admisible d S) (i : ℕ) :
    minimo i+marca S i≤minimo (i+1)+marca S (i+1) ∧
      minimo (i+1)+marca S (i+1)≤minimo i+marca S i+1 := by
  have a := siguiente i
  have b : marca S i≤minimo (i+1)-minimo i := by
    by_cases f : marca S i=0
    · omega
    obtain ⟨l,r⟩ := activa h f
    rw [l,uno r]
    omega
  rw [show marca S (i+1)=(if i∈S then 1 else 0) from rfl]
  by_cases t : i∈S
  · have u : minimo (i+1)=minimo i := (h i t).2
    rw [ite_eq_left t]
    omega
  rw [ite_eq_right t]
  omega

theorem posible (h : Admisible d S) : Posible (perfil d S) (d+2) := by
  refine ⟨by simp [perfil,marca,show minimo 0=0 by decide +kernel],?_⟩
  intro i u
  rw [perfil,ite_eq_left (by omega),perfil]
  split
  · exact desplaza h i
  next =>
    rw [show i=d+1 by omega,marca,ite_eq_right (show d∉S from fun t=>(lt_irrefl d) (h d t).1)]
    omega

end CodexBAvocetasCambiarCualquierConjuntoDePausasInteriores
#print axioms CodexBAvocetasCambiarCualquierConjuntoDePausasInteriores.activa
#print axioms CodexBAvocetasCambiarCualquierConjuntoDePausasInteriores.desplaza
#print axioms CodexBAvocetasCambiarCualquierConjuntoDePausasInteriores.posible
