import CodexBAvocetasUnSoloCorteParaRetrocederEnLaFaseNormalizada

/- Codex B · R1984 · Avocetas. La trayectoria real determina un estado final único del lector. Al deshacer los dos bits de una fecha se recuperan exactamente la potencia, la distancia y un intervalo para la fase. -/
namespace CodexBAvocetasLosCincoEnterosQueVuelvenDesdeLaReunion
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

structure Estado where
  p : ℕ
  l : ℕ
  u : ℕ
  q : ℕ
  d : ℕ

def Responde (v : Estado) (α : ℚ) (i n j : ℕ) :=
  0<v.p ∧ Entre v.p v.l v.u (relativa α i n) ∧
  v.q=potencia i n (n+j) ∧ v.d=distancia i n (n+j)

def raiz : Estado := ⟨1,1,3,1,0⟩

theorem fin (w : Franja α L n) (h : Paralela L n (n+j)) : Responde raiz α L n j := by
  refine ⟨by decide,?_,?_,(cerrado h).symm⟩
  · simpa [Entre,raiz] using rango w le_rfl
  simp [raiz,potencia,h.2.1]

theorem inicio {v : Estado} (w : Franja α L n) (e : Responde v α 0 n j) :
    v.q=1 ∧ v.d=j ∧ 2*v.l<3*v.p := by
  have b := e.2.1.1
  simp [relativa,inversa,peso] at b
  have p : 0<(v.p:ℚ) := by exact_mod_cast e.1
  have z : (2:ℚ)*v.l<3*v.p := by linarith only [b,mul_lt_mul_of_pos_left w.2.1 p]
  exact ⟨by simpa [potencia,peso] using e.2.2.1,
    by simpa [distancia,potencia,peso,iterar] using e.2.2.2,by exact_mod_cast z⟩

def previo (v : Estado) (a t : ℕ) : Estado :=
  let r := v.p*3^a
  ⟨r,max (2*v.l) r,min (2*v.u) (3*r),v.q*3^a/3^t,(2*v.d+v.q*a-t)/3^t⟩

theorem regresa {v : Estado} (w : Franja α L n) (h : Paralela L n (n+j))
    (l : i<L) (e : Responde v α (i+1) n j) :
    Responde (previo v (iterar i n%2) (iterar i (n+j)%2)) α i n j := by
  refine ⟨Nat.mul_pos e.1 (by positivity),retrocede w l e.1 e.2.1,?_,?_⟩
  · simp only [previo,e.2.2.1,pesos h l,Nat.mul_div_cancel _ (show 0<3^(iterar i (n+j)%2) by positivity)]
  simp only [previo,e.2.2.1,e.2.2.2,siguiente h l,Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ (show 0<3^(iterar i (n+j)%2) by positivity)]

end CodexBAvocetasLosCincoEnterosQueVuelvenDesdeLaReunion
#print axioms CodexBAvocetasLosCincoEnterosQueVuelvenDesdeLaReunion.fin
#print axioms CodexBAvocetasLosCincoEnterosQueVuelvenDesdeLaReunion.inicio
#print axioms CodexBAvocetasLosCincoEnterosQueVuelvenDesdeLaReunion.regresa
