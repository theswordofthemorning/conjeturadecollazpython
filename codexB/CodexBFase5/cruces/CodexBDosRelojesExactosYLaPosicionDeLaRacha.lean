import CodexBLaColaDePotenciasDeDos

/- Codex B · R625. Se eligen el peso y la primera llegada con umbral lineal. Al aumentar la fecha con peso fijo, el error absoluto permanece acotado. -/
namespace CodexBDosRelojesExactosYLaPosicionDeLaRacha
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
open CodexBLaPruebaDeUnBloqueInverso (Bloque HayBloque)
open CodexBSietePasosPorCadaTresImpares (inverso)
open CodexBDelCocienteAUnaFilaDeViajeros (Fila dobles fila resto)
open CodexBUnaFranjaParaTodosLosPrefijos (Franja franjas)
open CodexBLaPrimeraLlegadaTieneHorario (Primera Racha llega unica)
open CodexBLaDemoraSobreElLogaritmo (bits precisa)
open CodexBUnErrorAbsolutoAlRetroceder (Acotado simple compone coste cuarto guarda)
open CodexBAjustarLaDuracionDelBloqueInverso (ultimo rellena)
open CodexBUnDestinoExactoEnSieteTercios (exacto)
open CodexBElMismoMargenParaBloquesEnteros (Lote Uniforme uniforme)
open CodexBLaColaDePotenciasDeDos (PrimeraConPeso Calendario levanta)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def techo (w C : ℕ) := (7*w+2)/3+C

def Localizada (L w D b : ℕ) := ∃ x, 0<x ∧ ∀ i≤L,
  PrimeraConPeso w D (x+i) ∧ 3^w*(x+i)≤2^D ∧ 2^D≤3^w*(x+i)+2^b

theorem cubre (e : Calendario L w D d R) (p : d+R≤b) :
    Localizada L w D b := by
  have u : 2^d*R≤2^b := by
    apply (Nat.mul_le_mul_left (2^d) (Nat.lt_two_pow_self (n:=R)).le).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) p
  obtain ⟨x,q,t⟩ := e
  exact ⟨x,q,fun i g=>by obtain ⟨a,l,r⟩ := t i g;exact ⟨a,l,by omega⟩⟩

theorem exactos (L : ℕ) : ∃ W C, ∀ w≥W, ∀ D≥techo w C,
    Localizada L w D (techo w C) := by
  obtain ⟨W,C,R,f⟩ := uniforme L
  refine ⟨W,C+R+2,fun w p D h=>?_⟩
  let d := (7*w+2)/3+C
  unfold techo at *
  exact cubre (levanta f p (by unfold d;omega : 7*w+C≤3*d) (by unfold d;omega))
    (by unfold d;omega)

theorem precision (L : ℕ) : ∃ W C, ∀ w≥W, ∀ j D, techo w C+j≤D →
    ∃ x, 0<x ∧ ∀ i≤L, PrimeraConPeso w D (x+i) ∧
      3^w*(x+i)≤2^D ∧ 2^j*2^D≤2^j*(3^w*(x+i))+2^D := by
  obtain ⟨W,C,f⟩ := exactos L
  refine ⟨W,C,fun w h j D g=>?_⟩
  obtain ⟨x,a,r⟩ := f w h D (by omega)
  refine ⟨x,a,fun i l=>?_⟩
  obtain ⟨p,u,t⟩ := r i l
  refine ⟨p,u,(Nat.mul_le_mul_left _ t).trans ?_⟩
  rw [mul_add,←pow_add]
  exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega)) _

end CodexBDosRelojesExactosYLaPosicionDeLaRacha
#print axioms CodexBDosRelojesExactosYLaPosicionDeLaRacha.cubre
#print axioms CodexBDosRelojesExactosYLaPosicionDeLaRacha.exactos
#print axioms CodexBDosRelojesExactosYLaPosicionDeLaRacha.precision
