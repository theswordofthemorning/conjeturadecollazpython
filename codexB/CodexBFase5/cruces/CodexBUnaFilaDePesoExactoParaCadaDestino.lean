import CodexBLaCifraDelCocienteDoblado

/- Codex B · R615. Cuando se elige el intervalo de una octava completa basta un solo peso de acceso para todas las unidades. -/
namespace CodexBUnaFilaDePesoExactoParaCadaDestino
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBIdentidad (shortcut)
open CodexBTrazo (Trazo junta)
open CodexBElPrecioDeUnCicloDesconocido (Periodico)
open CodexBElSaldoDeImparesAlLlegarAUno (altura saldo traza cruce)
open CodexBLaDesigualdadDeDosRecorridos (intervalo)
open CodexBUnaMarcaQueBajaAlDuplicar (reloj)
open CodexBElErrorDependeDeLosPares (peso_le)
open CodexBUnaFranjaParaTodosLosPrefijos (Ventana)
open CodexBTodosLosColoresBajoCadaPrefijo (coloca)
open CodexBLosTresLugaresDeUnaCandidata (DosRamas)
open CodexBUnaUveSinVecinosDeSuClaseEnNingunaEscala (Viva)
open CodexBElRestoDeUnaRutaInversa (Ruta Cola cero siguiente)
open CodexBLaDemoraSobreElLogaritmo (bits precisa)
open CodexBDelCocienteAUnaFilaDeViajeros (Fila fila resto)
open CodexBUnaFranjaParaTodosLosPrefijos (Franja franjas)
open CodexBLaPrimeraLlegadaTieneHorario (Primera Racha cinco llega unica)
open CodexBLaCifraDelCocienteDoblado (cabeza cifra limites margen paso)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Fijo (L s H : ℕ) := ∀ v, v%3≠0 → ∀ n, cifra s v+H≤n →
  ∃ x, Fila 1 L n v x (n-cifra s v+2*s) s

theorem posicion (s : ℕ) (p : 0<v) : Ventana 1 (cifra s v) (cabeza s v) := by
  have t : 0<cabeza s v := p.trans_le (limites ..).1
  have a := Nat.pow_log_le_self 2 t.ne'
  have b := Nat.lt_pow_succ_log_self (by decide : 1<2) (cabeza s v)
  rw [pow_succ] at b
  simpa only [Ventana,cifra,bits,mul_one] using And.intro a b

theorem fijo (L : ℕ) : ∃ s H, 0<s ∧ Fijo L s H := by
  obtain ⟨W,f⟩ := franjas L
  obtain ⟨H,g⟩ := f (W+1) (by omega)
  refine ⟨W+1,H,by omega,fun v u n e=>?_⟩
  obtain ⟨t,q⟩ := g (n-cifra (W+1) v) (by omega) _ (resto u (by omega : 0<W+1) (2*(W+1)))
    (Nat.mod_lt _ (by positivity))
  have p := posicion (W+1) (by omega : 0<v)
  unfold cabeza at p
  have r := fila p q
  rwa [Nat.sub_add_cancel (by omega : cifra (W+1) v≤n)] at r

def fecha (s n v t : ℕ) : ℤ := (n:ℤ)+2*s+4+t-cifra s v
def impares (s v t : ℕ) : ℤ := (s:ℤ)+1+peso t v
def balance (s n v t : ℕ) : ℤ := 2*impares s v t-fecha s n v t

theorem pone (b : Fijo L s H) (u : v%3≠0) (a : cifra s v+H≤n) (h : iterar t v=5) :
    ∃ x D W : ℕ, (D:ℤ)=fecha s n v t ∧ (W:ℤ) = impares s v t ∧ Racha 1 L n x D W := by
  obtain ⟨x,p⟩ := b _ u _ a
  refine ⟨x,n-cifra s v+2*s+t+4,s+peso t v+1,by unfold fecha;omega,
    by unfold impares;omega,fun i g=>?_⟩
  exact ⟨(p i g).1,cinco (junta (p i g).2 ⟨h,rfl⟩)⟩

end CodexBUnaFilaDePesoExactoParaCadaDestino
#print axioms CodexBUnaFilaDePesoExactoParaCadaDestino.posicion
#print axioms CodexBUnaFilaDePesoExactoParaCadaDestino.fijo
#print axioms CodexBUnaFilaDePesoExactoParaCadaDestino.pone
