import CodexBAvocetasElFiltroDeLosDosBitsSigueLaParejaReal

/- Codex B · R1986 · Avocetas. El lector inverso sólo certifica cuando se han agotado todas las ramas y no se ha visto una distancia inicial positiva distinta de seis. Llegar al límite de pasos no certifica nada. -/
namespace CodexBAvocetasUnLectorDeSufijosQueExcluyeDistanciasSinTope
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
open CodexBAvocetasElFiltroDeLosDosBitsSigueLaParejaReal (pasa valida)

def marca (v : Estado) := decide (v.q=1 ∧ 0<v.d ∧ v.d≠6 ∧ 2*v.l<3*v.p)

def revisa (Q : ℕ) : ℕ → Estado → Bool
  | 0,_ => false
  | k+1,v =>
    (!marca v) &&
    ((!pasa Q v 0 0) || revisa Q k (previo v 0 0)) &&
    ((!pasa Q v 0 1) || revisa Q k (previo v 0 1)) &&
    ((!pasa Q v 1 0) || revisa Q k (previo v 1 0)) &&
    ((!pasa Q v 1 1) || revisa Q k (previo v 1 1))

theorem conserva {v : Estado} (p : revisa Q (k+1) v=true)
    (t : a=0 ∨ a=1) (z : b=0 ∨ b=1) (g : pasa Q v a b=true) :
    revisa Q k (previo v a b)=true := by
  rcases t with rfl|rfl <;> rcases z with rfl|rfl <;>
    simp only [revisa,g,Bool.not_true,Bool.false_or,Bool.and_eq_true] at p <;> tauto

theorem obliga {v : Estado} (w : Franja α L n) (h : Paralela L n (n+j))
    (b : Rota L n (n+j)) (u : Techo H L n j) (a : 0<j) (l : i≤L)
    (e : Responde v α i n j) (p : revisa (3^H) k v=true) : j=6 := by
  induction k generalizing i v with
  | zero => simp [revisa] at p
  | succ k ih =>
    cases i with
    | zero =>
      by_contra g
      obtain ⟨s,t,f⟩ := inicio w e
      have z : marca v=true := decide_eq_true ⟨s,t.symm ▸ a,t.symm ▸ g,f⟩
      simp [revisa,z] at p
    | succ i =>
      have r := conserva p (Nat.mod_two_eq_zero_or_one (iterar i n))
        (Nat.mod_two_eq_zero_or_one (iterar i (n+j))) (valida w h b u l e)
      exact ih (by omega : i≤L) (regresa w h l e) r

end CodexBAvocetasUnLectorDeSufijosQueExcluyeDistanciasSinTope
#print axioms CodexBAvocetasUnLectorDeSufijosQueExcluyeDistanciasSinTope.conserva
#print axioms CodexBAvocetasUnLectorDeSufijosQueExcluyeDistanciasSinTope.obliga
