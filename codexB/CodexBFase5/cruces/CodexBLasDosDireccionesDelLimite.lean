import CodexBLaCopiaCompletaHastaCualquierAltura

/- Codex B · R530. Mover las raíces después de fijar la altura siempre deja árboles idénticos. Fijar primero las raíces y luego dejar crecer la altura sólo deja copias si Collatz es cierta. -/
namespace CodexBLasDosDireccionesDelLimite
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
open CodexBLaDiferenciaPersisteConPesoFijo (Distingue franja)
open CodexBDosPrefijosEnCualquierProgresion (Separa tramos)
open CodexBTodasLasFilasSonDistintas (Perfil inyectiva)
open CodexBUnRectanguloEnteroAUnaMismaFecha (Cuadro cuadro)
open CodexBLaCopiaCompletaHastaCualquierAltura (Copia arboles)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def IgualHasta (P : ℕ → Prop) (N p q : ℕ) :=
  ∀ k≤N, ∀ i<2^k, P (2^k*p+i) ↔ P (2^k*q+i)

theorem muchas (l : 0<x) (u : 0<m) (e : 0<r) (a N K : ℕ) :
    ∃ H, ∀ d≥H, ∃ j, Ventana r d j ∧ Ventana r d (j+N) ∧
      ∀ i≤N, ∀ k≤K, ∀ t<2^k, color a m x (2^k*(j+i)+t) := by
  obtain ⟨z,v⟩ := CodexBUmbralDeVentanas.unidad x l
  obtain ⟨k,w,_,H,f⟩ := arboles v u e a N K 0
  refine ⟨H,fun d h=>?_⟩
  obtain ⟨j,b,c,r⟩ := f d h
  refine ⟨j,b,c,fun i t n p q s=>?_⟩
  exact (CodexBIdentidad.shortcut ..).mpr
    ⟨z,(d-(K-n))+k,by rw [sumar _ k,(r i t n p q s).1,quita]⟩

theorem prefijos_moviles (l : 0<x) (u : 0<m) (e : 0<r) (a K : ℕ) :
    ∃ H, ∀ d≥H, ∃ j, Ventana r d j ∧ Ventana r d (j+1) ∧
      IgualHasta (color a m x) K j (j+1) := by
  obtain ⟨H,f⟩ := muchas l u e a 1 K
  refine ⟨H,fun d h=>?_⟩
  obtain ⟨j,b,c,t⟩ := f d h
  exact ⟨j,b,c,fun k g i v=>iff_of_true (t 0 (by decide) k g i v) (t 1 le_rfl k g i v)⟩

theorem prefijos_fijos (l : 0<x) (u : 0<m) (e : 0<p) (t : 0<q) (v : p≠q) (a : ℕ) :
    Collatz ↔ ∀ K, IgualHasta (color a m x) K p q := by
  constructor
  · intro h _ k _ i _
    unfold color linea
    apply iff_of_true <;> apply todos h l <;> positivity
  intro h
  by_contra g
  obtain ⟨H,b⟩ := CodexBDosPrefijosEnCualquierProgresion.alto g l v u a
  obtain ⟨i,_,o,c⟩ := b H le_rfl
  exact c (h H H le_rfl i o)

theorem sin_corte (g : ¬Collatz) (l : 0<x) (u : 0<m) (a K H : ℕ) :
    ∃ j>H, IgualHasta (color a m x) K j (j+1) ∧
      ∃ L>K, ∀ d≥L, ∃ t, 0<t ∧ t<2^d ∧ Separa (color a m x) j (j+1) d t := by
  obtain ⟨D,f⟩ := prefijos_moviles l u (by decide : 0<1) a K
  obtain ⟨j,b,_,t⟩ := f (max D H) (by omega)
  have o := b.1
  rw [mul_one] at o
  have v := Nat.lt_two_pow_self (n:=max D H)
  obtain ⟨L,y⟩ := CodexBDosPrefijosEnCualquierProgresion.alto g l (by omega : j≠j+1) u a
  exact ⟨j,by omega,t,max (K+1) L,by omega,fun d z=>y d (by omega)⟩

end CodexBLasDosDireccionesDelLimite
#print axioms CodexBLasDosDireccionesDelLimite.muchas
#print axioms CodexBLasDosDireccionesDelLimite.prefijos_moviles
#print axioms CodexBLasDosDireccionesDelLimite.prefijos_fijos
#print axioms CodexBLasDosDireccionesDelLimite.sin_corte
