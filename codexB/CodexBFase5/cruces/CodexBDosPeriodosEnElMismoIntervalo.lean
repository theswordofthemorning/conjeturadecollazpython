import CodexBLaIgualdadPasaATodasLasEscalasMixtas

/- Codex B · R518. Si la longitud del intervalo cubre la suma de dos periodos, su máximo común divisor también es un periodo. Se conserva el intervalo entero en cada resta. -/
namespace CodexBDosPeriodosEnElMismoIntervalo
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Periodo (P : ℕ → Prop) (L U k : ℕ) := ∀ i, L ≤ i → i+k<U → (P i ↔ P (i+k))

theorem resta (h : Periodo P L U s) (g : Periodo P L U t) (v : s≤t)
    (l : L+s+t≤U) : Periodo P L U (t-s) := by
  intro i a b
  by_cases e : i+t<U
  · have f := h (i+(t-s)) (by omega) (by omega)
    rw [show i+(t-s)+s = i+t by omega] at f
    exact (g i a e).trans f.symm
  have f := h (i-s) (by omega) (by omega)
  have w := g (i-s) (by omega) (by omega)
  rw [show i-s+s = i by omega] at f
  rw [show i-s+t = i+(t-s) by omega] at w
  exact f.symm.trans w

theorem comun {s t : ℕ} (h : Periodo P L U s) (g : Periodo P L U t)
    (l : L+s+t≤U) : Periodo P L U (s.gcd t) := by
  by_cases a : s=0
  · simpa only [a,Nat.gcd_zero_left] using g
  by_cases b : t=0
  · simpa only [b,Nat.gcd_zero_right] using h
  rcases le_total s t with v|v
  · rw [←Nat.gcd_sub_self_right v]
    exact comun h (resta h g v l) (by omega)
  rw [Nat.gcd_comm,←Nat.gcd_sub_self_right v]
  exact comun g (resta g h v (by omega)) (by omega)
termination_by s+t
decreasing_by all_goals omega

theorem distancia (h : Periodo P L U k) (l : L ≤ i) (g : i+k*n<U) :
    P i ↔ P (i+k*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,←add_assoc] at g ⊢
    exact (ih (by omega)).trans (h _ (by omega) g)

theorem junta (h : Periodo P L U k)
    (l : L ≤ i) (v : i<U) (q : L≤j) (e : j<U) (t : i%k=j%k) : P i ↔ P j := by
  have f (i j : ℕ) (a : L ≤ i) (b : j<U) (d : i≤j) (u : i%k=j%k) : P i ↔ P j := by
    obtain ⟨n,r⟩ := Nat.exists_eq_add_of_le (Nat.div_le_div_right d : i/k≤j/k)
    have w := Nat.mod_add_div j k
    rw [r,mul_add,←add_assoc,←u,Nat.mod_add_div] at w
    rw [←w] at b ⊢
    exact distancia h a b
  rcases le_total i j with z|z
  · exact f i j l e z t
  exact (f j i q v z t.symm).symm

end CodexBDosPeriodosEnElMismoIntervalo
#print axioms CodexBDosPeriodosEnElMismoIntervalo.resta
#print axioms CodexBDosPeriodosEnElMismoIntervalo.comun
#print axioms CodexBDosPeriodosEnElMismoIntervalo.distancia
#print axioms CodexBDosPeriodosEnElMismoIntervalo.junta
