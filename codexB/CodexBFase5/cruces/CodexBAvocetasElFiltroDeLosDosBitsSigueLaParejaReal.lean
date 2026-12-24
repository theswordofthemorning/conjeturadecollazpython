import CodexBAvocetasLosCincoEnterosQueVuelvenDesdeLaReunion

/- Codex B · R1985 · Avocetas. Una rama admisible tiene intervalo no vacío, cocientes exactos, distancia estrictamente positiva y potencia a lo sumo tres elevado al techo de exceso. -/
namespace CodexBAvocetasElFiltroDeLosDosBitsSigueLaParejaReal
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
open CodexBAvocetasElExcesoDeImparesYLaDistanciaAntesDelPrimerEncuentro (Techo antes limita baja)
open CodexBAvocetasUnSoloCorteParaRetrocederEnLaFaseNormalizada (PasoFase retrocede)
open CodexBAvocetasLosCincoEnterosQueVuelvenDesdeLaReunion (Estado Responde raiz fin inicio previo regresa)

def pasa (Q : ℕ) (v : Estado) (a t : ℕ) : Bool :=
  let r := previo v a t
  decide (r.l<r.u ∧ 0<r.q ∧ r.q≤Q ∧ 0<r.d ∧
    v.q*3^a=r.q*3^t ∧ 2*v.d+v.q*a=3^t*r.d+t)

theorem valida {v : Estado} (w : Franja α L n) (h : Paralela L n (n+j))
    (b : Rota L n (n+j)) (u : Techo H L n j)
    (l : i<L) (e : Responde v α (i+1) n j) :
    pasa (3^H) v (iterar i n%2) (iterar i (n+j)%2)=true := by
  let r := previo v (iterar i n%2) (iterar i (n+j)%2)
  have g : Responde r α i n j := regresa w h l e
  have p : r.l<r.u := by exact_mod_cast lt_of_le_of_lt g.2.1.1 g.2.1.2
  unfold pasa
  dsimp only
  apply decide_eq_true
  refine ⟨p,?_⟩
  rw [←show r=previo v (iterar i n%2) (iterar i (n+j)%2) from rfl,
    g.2.2.1,g.2.2.2,e.2.2.1,e.2.2.2]
  exact ⟨by unfold potencia;positivity,limita u l.le,antes h b l,pesos h l,siguiente h l⟩

end CodexBAvocetasElFiltroDeLosDosBitsSigueLaParejaReal
#print axioms CodexBAvocetasElFiltroDeLosDosBitsSigueLaParejaReal.valida
