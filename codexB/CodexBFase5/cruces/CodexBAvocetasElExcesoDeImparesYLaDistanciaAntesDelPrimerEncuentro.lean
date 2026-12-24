import CodexBAvocetasTreintaYTresPasosYVeintisietePosicionesSonLosDosMinimos

/- Codex B · R1982 · Avocetas. Al mirar hacia atrás desde la primera reunión ordenada, la distancia corregida siempre es positiva antes del final. El límite sobre el exceso de impares se expresa por una potencia de tres. -/
namespace CodexBAvocetasElExcesoDeImparesYLaDistanciaAntesDelPrimerEncuentro
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso (potencia cubierto)
open CodexBAvocetasEnUnTramoDePesosIgualesSeGastanLosBitsDeLaDistancia (Rota distintas)
open CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos (primera)
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (relativa rango avanza)
open CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas (distancia descompone pesos)
open CodexBAvocetasLaTransicionEnteraDeLasDosVisitas (siguiente)
open CodexBAvocetasElIntervaloSeActualizaConTresEnteros (Entre)
open CodexBAvocetasUnLectorEnteroQueSoloAfirmaElDescarte (cerrado)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ}

def Techo (H L n j : ℕ) := ∀i≤L,peso i (n+j)≤peso i n+H

theorem antes (h : Paralela L n (n+j)) (b : Rota L n (n+j)) (l : i<L) :
    0<distancia i n (n+j) := by
  by_contra! t
  have v := descompone h l.le
  have a := cubierto h l.le
  rw [mul_add,mul_one,←mul_assoc,mul_comm _ 2,mul_assoc] at a
  have r : potencia i n (n+j)≤1 := by omega
  have e : peso i n=peso i (n+j) := by
    have g := h.2.2 i l.le
    have z : peso i (n+j)-peso i n≤0 := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp
      (show 3^(peso i (n+j)-peso i n)≤3^0 from r)
    omega
  have w := distintas h l b e
  rw [potencia,e,Nat.sub_self,pow_zero,one_mul] at v
  omega

theorem limita (h : Techo H L n j) (l : i≤L) : potencia i n (n+j)≤3^H :=
  Nat.pow_le_pow_right (by decide) (show peso i (n+j)-peso i n≤H by have := h i l;omega)

theorem baja (h : Techo H L n j) (l : i≤L) : Techo H i n j :=
  fun _ p=>h _ (p.trans l)

end CodexBAvocetasElExcesoDeImparesYLaDistanciaAntesDelPrimerEncuentro
#print axioms CodexBAvocetasElExcesoDeImparesYLaDistanciaAntesDelPrimerEncuentro.antes
#print axioms CodexBAvocetasElExcesoDeImparesYLaDistanciaAntesDelPrimerEncuentro.limita
#print axioms CodexBAvocetasElExcesoDeImparesYLaDistanciaAntesDelPrimerEncuentro.baja
