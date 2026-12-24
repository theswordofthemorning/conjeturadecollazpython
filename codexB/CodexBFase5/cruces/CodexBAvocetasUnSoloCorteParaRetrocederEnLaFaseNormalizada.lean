import CodexBAvocetasElExcesoDeImparesYLaDistanciaAntesDelPrimerEncuentro

/- Codex B · R1983 · Avocetas. Al deshacer el bit a se multiplica la fase actual por dos y se divide por tres elevado a ese bit. La intersección con el intervalo inicial conserva todos los bordes. -/
namespace CodexBAvocetasUnSoloCorteParaRetrocederEnLaFaseNormalizada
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

def PasoFase (p l u a : ℕ) (γ : ℚ) :=
  Entre (p*3^a) (max (2*l) (p*3^a)) (min (2*u) (3*(p*3^a))) γ

theorem retrocede (w : Franja α L n) (b : i<L) (v : 0<p)
    (g : Entre p l u (relativa α (i+1) n)) :
    PasoFase p l u (iterar i n%2) (relativa α i n) := by
  have a := rango w b.le
  have e := avanza α i n
  have t : 0<(p:ℚ)*3^(iterar i n%2) := by positivity
  have y : (p:ℚ)*3^(iterar i n%2)*relativa α i n=2*(p*relativa α (i+1) n) := by
    rw [mul_assoc,←e];ring
  have z := mul_le_mul_of_nonneg_left a.1 t.le
  have q := mul_lt_mul_of_pos_left a.2 t
  unfold PasoFase Entre
  push_cast
  exact ⟨max_le (by linarith only [g.1,y]) (by linarith only [z]),
    lt_min (by linarith only [g.2,y]) (by linarith only [q])⟩

end CodexBAvocetasUnSoloCorteParaRetrocederEnLaFaseNormalizada
#print axioms CodexBAvocetasUnSoloCorteParaRetrocederEnLaFaseNormalizada.retrocede
