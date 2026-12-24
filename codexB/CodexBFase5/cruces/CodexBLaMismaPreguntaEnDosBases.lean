import CodexBUnSufijoBinarioEsUnSufijoTernario

/- Codex B · R516. Dos prefijos dan siempre la misma respuesta a los sufijos binarios no nulos si y sólo si la dan a los sufijos ternarios que terminan en 1 o 2. -/
namespace CodexBLaMismaPreguntaEnDosBases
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Binarios (x p q : ℕ) := ∀ d i, 0 < i → i<2^d →
  (Identicos x (2^d*p+i) ↔ Identicos x (2^d*q+i))

def Ternarios (x p q : ℕ) := ∀ w y, y%3≠0 → y<3^w →
  (Identicos x (3^w*p+y) ↔ Identicos x (3^w*q+y))

theorem guarda (h : Trazo d w i y) (p x : ℕ) :
    Identicos x (2^d*p+i) ↔ Identicos x (3^w*p+y) := by
  have v : Identicos (2^d*p+i) (3^w*p+y) :=
    (CodexBIdentidad.shortcut ..).mpr ⟨d,0,by rw [(levanta h p).1,iterar]⟩
  exact ⟨fun t=>identicos_trans t v,fun t=>identicos_trans t (identicos_symm v)⟩

theorem lectura (h : Trazo d w i y) (x p q : ℕ) :
    (Identicos x (2^d*p+i) ↔ Identicos x (2^d*q+i)) ↔
    (Identicos x (3^w*p+y) ↔ Identicos x (3^w*q+y)) := by
  rw [guarda h,guarda h]

theorem dos (x p q : ℕ) : Binarios x p q ↔ Ternarios x p q := by
  constructor
  · intro f w y u l
    obtain ⟨i,v,t,h⟩ := escribe u l
    exact (lectura h x p q).mp (f _ _ v t)
  intro f d i v t
  obtain ⟨u,l⟩ := borra v t
  have h : Trazo d (peso d i) i (iterar d i) := ⟨rfl,rfl⟩
  exact (lectura h x p q).mpr (f _ _ u l)

theorem observa (t : Binarios x p q) : color 1 3 x p ↔ color 1 3 x q := by
  have f := (dos ..).mp t 1 1 (by decide) (by decide)
  simpa only [color,linea,pow_one,add_comm 1] using f

theorem simetria (t : Binarios x p q) : Binarios x q p := fun d i h l=>(t d i h l).symm

end CodexBLaMismaPreguntaEnDosBases
#print axioms CodexBLaMismaPreguntaEnDosBases.guarda
#print axioms CodexBLaMismaPreguntaEnDosBases.lectura
#print axioms CodexBLaMismaPreguntaEnDosBases.dos
#print axioms CodexBLaMismaPreguntaEnDosBases.observa
#print axioms CodexBLaMismaPreguntaEnDosBases.simetria
