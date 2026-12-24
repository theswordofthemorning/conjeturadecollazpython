import CodexBAvocetasLaReglaDeLaDistinta

/- Codex B · R975 · Avocetas. Sin salida horizontal en ningún momento se obtiene una cadena de R930 para la fila original, con reglas explícitas de período 2B. No se presupone periodicidad. -/
namespace CodexBAvocetasUnaCadenaPeriodicaForzada
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasUnaFilaConDosEscalas (h identidad)
open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBVentanaTernaria (largo periodo potencia)
open CodexBAvocetasElOrdenCompletoDelDos (divide_orden)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b c d r i j k l m n B D w s : ℕ} {f g : Fila}
open CodexBAvocetasLaPosicionDistinta (Punto Distinta Sale tres una)
open CodexBAvocetasElCambioQueSeElige (par crea interior activa sale)
open CodexBAvocetasLosTresDigitosDeUnaVuelta (Flecha escala)
open CodexBAvocetasDividirDentroDeTresPisos (giro queda resto origen coincide flecha)
open CodexBAvocetasTransportarLosTresBits (avanza alternativa)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open CodexBAvocetasLaVueltaExactaDeLaDistinta (vuelta paso suma dentro inversa caracteriza regreso)
open CodexBAvocetasLaVueltaCubreTodasLasParejas (todas cubre distintas)
open CodexBAvocetasUnaVueltaSinSalidas (Limpia Persiste Cambio conserva bloque rompe)
open CodexBAvocetasCincoReglasParaSeguirUnFallo (Legal mueve)
open CodexBAvocetasContarLasGananciasDeTritos (gana)
open CodexBAvocetasLaFraccionDeUnaExcepcion (afin)
open CodexBAvocetasUnaCadenaEnCadaAltura (Cadena)
open CodexBAvocetasLasDosColasPeriodicas (Periodica)
open CodexBAvocetasLaReglaDeLaDistinta (regla siempre alza)
def posiciones (c B z n : ℕ) := 3^n*c*par B (vuelta B z n)

def reglas (B z n : ℕ) := regla B (vuelta B z n)

theorem repite (p : Punto (3^k) z) (n : ℕ) :
    vuelta (3^k) z (n+2*3^k)=vuelta (3^k) z n := by
  rw [suma]
  exact (regreso (dentro (impar_D _) p n) _).mpr (dvd_refl _)

theorem periodica (p : Punto (3^k) z) : Periodica (reglas (3^k) z) 0 (2*3^k) :=
  ⟨by positivity,fun n _=>by rw [reglas,reglas,repite p]⟩

theorem altura (n s k : ℕ) : 3^(s+k+n)=3^n*3^s*3^k := by
  rw [add_comm (s+k),add_comm s k,pow_add,pow_add]
  ring

theorem cadena (u : Respeta f) (d : 3∣3^k) (p : Distinta f (3^s) (3^k) z)
    (t : Persiste f (3^s) (3^k) z) :
    Cadena (s+k) f (posiciones (3^s) (3^k) z) (reglas (3^k) z) := by
  constructor
  · intro n
    have w : Limpia f (3^s) (3^k) z n := fun i _=>t i
    have g := (conserva u (impar_D _) (by positivity) p w le_rfl).1
    obtain ⟨l,b,_⟩ := interior d g.1
    unfold CodexBAvocetasDosRamasRecuperanDocePisos.Cambio posiciones
    rw [altura]
    refine ⟨by positivity,?_,?_⟩
    · exact (Nat.mul_le_mul_left (3^n*3^s) b.le).trans_eq (by ring)
    rw [←mul_add]
    exact activa d g
  intro n
  have o : (3^n*3^s)%2=1 := by rw [←pow_add];exact impar_D _
  have a := alza (impar_D _) (dentro (impar_D _) p.1 n) o
  refine ⟨a.1,?_⟩
  unfold posiciones reglas
  rw [altura,paso,a.2,pow_succ',mul_assoc 3 (3^n) (3^s)]

end CodexBAvocetasUnaCadenaPeriodicaForzada
#print axioms CodexBAvocetasUnaCadenaPeriodicaForzada.repite
#print axioms CodexBAvocetasUnaCadenaPeriodicaForzada.periodica
#print axioms CodexBAvocetasUnaCadenaPeriodicaForzada.altura
#print axioms CodexBAvocetasUnaCadenaPeriodicaForzada.cadena
