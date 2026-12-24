import CodexBUnaFilaDePesoExactoParaCadaDestino

/- Codex B · R616. Una sucesión de tramos finales permite barrer las fechas de dos en dos y los pesos o los saldos de uno en uno. -/
namespace CodexBTresRelojesSobreUnaSolaRuta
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
open CodexBUnaFilaDePesoExactoParaCadaDestino (Fijo fijo fecha impares balance pone)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Marco (s H n v t : ℕ) :=
  v%3≠0 ∧ iterar t v=5 ∧ ∀ i≤t, cifra s (iterar i v)+H≤n

def Salto (F : ℕ → ℕ → ℤ) (b : ℤ) :=
  ∀ v t, 0<v → F v (t+1)≤F (T v) t+b

theorem desciende (a : Marco s H n v (t+1)) : Marco s H n (T v) t := by
  obtain ⟨u,l,r⟩ := a
  refine ⟨?_,by rwa [iterar] at l,fun i e=>?_⟩
  · unfold T
    split <;> omega
  have p := r (i+1) (by omega)
  rwa [iterar] at p

theorem intermedio {F : ℕ → ℕ → ℤ} {z b : ℤ}
    (p : 0<b) (h : Salto F b) (a : Marco s H n v t) (l : F 5 0≤z) (r : z≤F v t) :
    ∃ y k, Marco s H n y k ∧ z≤F y k ∧ F y k<z+b := by
  induction t generalizing v with
  | zero =>
    have e := a.2.1
    rw [iterar] at e
    subst v
    exact ⟨5,0,a,r,by omega⟩
  | succ t ih =>
    by_cases g : z≤F (T v) t
    · exact ih (desciende a) g
    have u := a.1
    have q := h v t (by omega)
    exact ⟨v,t+1,a,r,by omega⟩

theorem saltos (s n : ℕ) :
    Salto (fecha s n) 2 ∧ Salto (impares s) 1 ∧ Salto (balance s n) 1 := by
  refine ⟨fun v t p=>?_,fun v t p=>?_,fun v t p=>?_⟩
  · have h := paso s p
    unfold fecha
    omega
  · unfold impares
    rw [peso]
    omega
  have h := paso s p
  unfold balance fecha impares
  rw [peso]
  omega

theorem usa (f : Fijo L s H) (e : Marco s H n v t) :
    ∃ x D W : ℕ, (D:ℤ)=fecha s n v t ∧ (W:ℤ) = impares s v t ∧ Racha 1 L n x D W := by
  have l := e.2.2 0 (by omega)
  rw [iterar] at l
  exact pone f e.1 l e.2.1

end CodexBTresRelojesSobreUnaSolaRuta
#print axioms CodexBTresRelojesSobreUnaSolaRuta.desciende
#print axioms CodexBTresRelojesSobreUnaSolaRuta.intermedio
#print axioms CodexBTresRelojesSobreUnaSolaRuta.saltos
#print axioms CodexBTresRelojesSobreUnaSolaRuta.usa
