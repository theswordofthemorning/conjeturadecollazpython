import CodexBUnPrefijoCortoParaRegularLaEscala

/- Codex B · R610. Una fila de cualquier longitud toma prestado el destino de una potencia de dos y conserva el peso del tramo inicial. -/
namespace CodexBDelCocienteAUnaFilaDeViajeros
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
open CodexBLaPruebaDeUnBloqueInverso (Bloque HayBloque prueba prueba_bien)
open CodexBSietePasosPorCadaTresImpares (inverso)
open CodexBElRestoDeUnaRutaInversa (Cola Ruta cero prefijo extiende siguiente)
open CodexBUnCilindroSinCrucesCortos (domina)
open CodexBLaDemoraSobreElLogaritmo (bits demora avance precisa cabe sube)
open CodexBEligeLaDemoraDeUnaRuta (pide margen calendario)
open CodexBUnPrefijoCortoParaRegularLaEscala (Corte hay acerca)
open CodexBUnaFranjaParaTodosLosPrefijos (Franja franjas dentro)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Fila (p L n v x d w : ℕ) :=
  ∀ i≤L, Ventana p n (x+i) ∧ Trazo d w (x+i) v

theorem dobles (k v : ℕ) : Trazo k 0 (2^k*v) v := by
  have t : peso k 0=0 := by
    induction k with
    | zero => rw [peso]
    | succ k ih => simpa only [peso,show T 0=0 by decide +kernel,Nat.zero_mod,zero_add] using ih
  have f := (alzar k 0 v).2
  rw [zero_add,t] at f
  exact ⟨CodexBCopiasEnProgresion.quita ..,f⟩

theorem interior (e : Ventana p m q) (h : Ventana q n x) : Ventana p (n+m) x := by
  have a := Nat.mul_le_mul_left (2^n) e.1
  have b := Nat.mul_le_mul_left (2^n) (show q+1≤2^m*(p+1) from e.2)
  rw [Ventana,pow_add,mul_assoc,mul_assoc]
  exact ⟨a.trans h.1,h.2.trans_le b⟩

theorem resto (u : v%3≠0) (b : 0<w) (k : ℕ) :
    (2^k*v%3^w)%3≠0 := by
  have h : 3∣3^w := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le b
    rw [pow_add,pow_one]
    exact Nat.dvd_mul_right _ _
  rw [Nat.mod_mod_of_dvd _ h]
  exact CodexBPasoTernario.unidad v u k

theorem fila (e : Ventana p m (2^k*v/3^w)) (r : Franja d w (2^k*v%3^w) L t) :
    ∃ x, Fila p L (d+m) v x (d+k) w := by
  let q := 2^k*v/3^w
  refine ⟨2^d*q+t,fun i g=>?_⟩
  rw [add_assoc]
  refine ⟨interior e (dentro r q g),?_⟩
  have b := r.2.2 i g q
  unfold q at b
  rw [Nat.div_add_mod] at b
  exact junta b (dobles ..)

end CodexBDelCocienteAUnaFilaDeViajeros
#print axioms CodexBDelCocienteAUnaFilaDeViajeros.dobles
#print axioms CodexBDelCocienteAUnaFilaDeViajeros.interior
#print axioms CodexBDelCocienteAUnaFilaDeViajeros.resto
#print axioms CodexBDelCocienteAUnaFilaDeViajeros.fila
