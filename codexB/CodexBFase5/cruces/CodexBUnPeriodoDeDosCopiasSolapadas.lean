import CodexBDosPeriodosEnElMismoIntervalo

/- Codex B · R519. Si dos prefijos de distancia q no se distinguen, dos escalas a y a+c imponen un periodo c*q en el tramo común. -/
namespace CodexBUnPeriodoDeDosCopiasSolapadas
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm LlegaA1 llega_a_1_iff Collatz)
open CodexBLaFilaDeLosDieciocho (pico Acierta)
open CodexBTodasLasClasesEnCadaLinea (linea color positiva)
open CodexBUnSoloColorQueSeProlongue (todos)
open CodexBTrazo (Trazo)
open CodexBCopiasEnProgresion (quita)
open CodexBUnaFranjaParaTodosLosPrefijos (Ventana Franja franjas cabe levanta)
open CodexBDosPotenciasCasiIguales (cerca)
open CodexBAUnaHoraTodosLosDestinos (prepara)
open CodexBUnSufijoBinarioEsUnSufijoTernario (borra escribe)
open CodexBLaMismaPreguntaEnDosBases (Binarios Ternarios guarda observa simetria)
open CodexBLaIgualdadPasaATodasLasEscalasMixtas (Escala producto par)
open CodexBDosPeriodosEnElMismoIntervalo (Periodo junta)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem recorta (g : Binarios x p (p+q)) (v : Escala a) (t : Escala (a+c))
    (l : (a+c)*p≤L) (h : U≤a*(p+1)) :
    Periodo (color 1 3 x) L U (c*q) := by
  intro i s b
  have f := par g t (l.trans s) (by
    have u := Nat.mul_le_mul_right (p+1) (Nat.le_add_right a c)
    omega)
  have e := par g v (i:= i+c*q) (by
    have u := Nat.mul_le_mul_right p (Nat.le_add_right a c)
    omega) (b.trans_le h)
  rw [show i+c*q+a*q = i+(a+c)*q by ring] at e
  exact f.trans e.symm

theorem multiplo (g : Binarios x p (p+q)) (v : Escala a) (t : Escala (a+c))
    (e : Escala b) (l : b*((a+c)*p)≤L) (h : U≤b*(a*(p+1))) :
    Periodo (color 1 3 x) L U (b*(c*q)) := by
  rw [←mul_assoc]
  apply recorta g (producto e v)
  · rw [←mul_add]
    exact producto e t
  · rwa [←mul_add,mul_assoc]
  rwa [mul_assoc]

theorem comun (g : Binarios x p (p+q)) (v : Escala a) (t : Escala (a+c))
    (e : Escala b) (z : Escala d) (u : d≤b) (j : b.Coprime d)
    (l : b*((a+c)*p)≤L) (h : U≤d*(a*(p+1))) (w : L+b*(c*q)+d*(c*q)≤U) :
    Periodo (color 1 3 x) L U (c*q) := by
  have r := multiplo g v t e l (h.trans (Nat.mul_le_mul_right _ u))
  have s := multiplo g v t z ((Nat.mul_le_mul_right _ u).trans l) h
  have m := CodexBDosPeriodosEnElMismoIntervalo.comun r s w
  rwa [Nat.gcd_mul_right,j.gcd_eq_one,one_mul] at m

end CodexBUnPeriodoDeDosCopiasSolapadas
#print axioms CodexBUnPeriodoDeDosCopiasSolapadas.recorta
#print axioms CodexBUnPeriodoDeDosCopiasSolapadas.multiplo
#print axioms CodexBUnPeriodoDeDosCopiasSolapadas.comun
