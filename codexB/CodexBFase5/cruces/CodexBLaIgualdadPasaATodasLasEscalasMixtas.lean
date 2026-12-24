import CodexBLaMismaPreguntaEnDosBases

/- Codex B · R517. La igualdad de las respuestas se conserva al prolongar ambos prefijos con los mismos dígitos, incluso alternando las bases dos y tres. -/
namespace CodexBLaIgualdadPasaATodasLasEscalasMixtas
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Escala (c : ℕ) := ∀ {x p q}, Binarios x p q → ∀ i<c, Binarios x (c*p+i) (c*q+i)

theorem cabe_sufijo (t : i<c) (u : j<b) : b*i+j<b*c := by
  have h := Nat.mul_le_mul_left b (show i+1≤c from t)
  rw [Nat.mul_succ] at h
  omega

theorem dos (k : ℕ) : Escala (2^k) := by
  intro x p q f i l d j u h
  have v : 2^d*i+j<2^(d+k) := by rw [pow_add];exact cabe_sufijo l h
  have s := f (d+k) (2^d*i+j) (by omega) v
  rw [pow_add] at s
  simpa only [mul_add,mul_assoc,add_assoc] using s

theorem unidad (t : y%3≠0) (h : y<3^w) (i : ℕ) : (3^w*i+y)%3≠0 := by
  rcases w with _|w
  · rw [pow_zero] at h;omega
  rw [pow_succ,mul_right_comm _ 3 i,add_comm,Nat.add_mul_mod_self_right]
  exact t

theorem tres (k : ℕ) : Escala (3^k) := by
  intro x p q f i l
  apply (CodexBLaMismaPreguntaEnDosBases.dos ..).mpr
  intro w y t h
  have v : 3^w*i+y<3^(w+k) := by rw [pow_add];exact cabe_sufijo l h
  have s := (CodexBLaMismaPreguntaEnDosBases.dos ..).mp f (w+k) _ (unidad t h i) v
  rw [pow_add] at s
  simpa only [mul_add,mul_assoc,add_assoc] using s

theorem producto (u : Escala a) (v : Escala b) : Escala (a*b) := by
  intro x p q f i l
  have g : 0<a := by by_contra! t;rw [show a=0 by omega,zero_mul] at l;omega
  have s := u (v f (i/a) ((Nat.div_lt_iff_lt_mul g).mpr (by rwa [mul_comm b])))
    (i%a) (Nat.mod_lt i g)
  rw [mul_add,mul_add,add_assoc,add_assoc _ (a*(i/a)),Nat.div_add_mod,
    ←mul_assoc,←mul_assoc] at s
  exact s

theorem par (g : Binarios x p (p+q)) (v : Escala c) (l : c*p ≤ i) (t : i<c*(p+1)) :
    color 1 3 x i ↔ color 1 3 x (i+c*q) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.mul_succ] at t
  have u := observa (v g j (by omega))
  rw [mul_add,add_right_comm (c*p) (c*q) j] at u
  exact u

end CodexBLaIgualdadPasaATodasLasEscalasMixtas
#print axioms CodexBLaIgualdadPasaATodasLasEscalasMixtas.cabe_sufijo
#print axioms CodexBLaIgualdadPasaATodasLasEscalasMixtas.dos
#print axioms CodexBLaIgualdadPasaATodasLasEscalasMixtas.unidad
#print axioms CodexBLaIgualdadPasaATodasLasEscalasMixtas.tres
#print axioms CodexBLaIgualdadPasaATodasLasEscalasMixtas.producto
#print axioms CodexBLaIgualdadPasaATodasLasEscalasMixtas.par
