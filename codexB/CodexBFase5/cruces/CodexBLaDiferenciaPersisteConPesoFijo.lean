import CodexBUnSoloParDePrefijosBasta

/- Codex B · R522. Si dos prefijos son distintos y Collatz falla, se pueden separar con una continuación ternaria tan larga como se quiera y trasladar la diferencia a todas las profundidades binarias grandes. -/
namespace CodexBLaDiferenciaPersisteConPesoFijo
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
open CodexBLasCuatroEscalasDelPuente (marco variable_grande longitud)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Distingue (x i j : ℕ) := ¬(Identicos x i ↔ Identicos x j)

theorem resto (g : ¬Collatz) (l : 0<x) (b : p≠q) (W : ℕ) :
    ∃ w≥W, ∃ y, y%3≠0 ∧ y<3^w ∧ Distingue x (3^w*p+y) (3^w*q+y) := by
  have v : 3^W*p≠3^W*q := fun e=>b (Nat.eq_of_mul_eq_mul_left (by positivity) e)
  have t : ¬Ternarios x (3^W*p) (3^W*q) :=
    fun e=>g ((CodexBUnSoloParDePrefijosBasta.ternaria l v).mpr e)
  by_contra! u
  apply t
  intro k y h f
  have z : y<3^(k+W) := f.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  by_contra e
  exact u (k+W) (by omega) y h z (by unfold Distingue;rw [pow_add,mul_assoc,mul_assoc _ _ q];exact e)

theorem fija (g : ¬Collatz) (l : 0<x) (b : p≠q) (L N : ℕ) :
    ∃ w≥N, ∃ y, y%3≠0 ∧ y<3^w ∧ Distingue x (3^w*p+y) (3^w*q+y) ∧
      ∃ H, ∀ d≥H, ∃ t, Franja d w y L t := by
  obtain ⟨W,f⟩ := franjas L
  obtain ⟨w,u,y,v,s,e⟩ := resto g l b (max W N)
  obtain ⟨H,t⟩ := f w (by omega)
  exact ⟨w,by omega,y,v,s,e,H,fun d a=>t d a y v s⟩

theorem lleva (e : Distingue x (3^w*p+y) (3^w*q+y)) (t : Trazo d w i y) :
    Distingue x (2^d*p+i) (2^d*q+i) :=
  fun h=>e ((CodexBLaMismaPreguntaEnDosBases.lectura t x p q).mp h)

theorem franja (g : ¬Collatz) (l : 0<x) (b : p≠q) (L : ℕ) :
    ∃ H, ∀ d≥H, ∃ t, 0<t ∧ t+L<2^d ∧ ∀ i≤L, Distingue x (2^d*p+(t+i)) (2^d*q+(t+i)) := by
  obtain ⟨w,_,y,_,_,e,H,t⟩ := fija g l b L 0
  refine ⟨H,fun d h=>?_⟩
  obtain ⟨n,v,j,c⟩ := t d h
  refine ⟨n,v,j,fun i b=>lleva e ?_⟩
  simpa only [mul_zero,zero_add] using c i b 0

end CodexBLaDiferenciaPersisteConPesoFijo
#print axioms CodexBLaDiferenciaPersisteConPesoFijo.resto
#print axioms CodexBLaDiferenciaPersisteConPesoFijo.fija
#print axioms CodexBLaDiferenciaPersisteConPesoFijo.lleva
#print axioms CodexBLaDiferenciaPersisteConPesoFijo.franja
