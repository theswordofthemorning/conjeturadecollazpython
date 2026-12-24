import CodexBUnErrorAbsolutoAlRetroceder

/- Codex B · R621. Se puede truncar el último bloque al peso pedido. En los demás se agregan pasos pares hasta cubrir el doble del peso. -/
namespace CodexBAjustarLaDuracionDelBloqueInverso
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem quita (u : x%3≠0) (a : w≤peso d x) :
    ∃ i≤d, ∃ z, z%3≠0 ∧ Trazo i w z (iterar d x) := by
  induction d generalizing x with
  | zero =>
    rw [peso] at a
    exact ⟨0,by omega,x,u,rfl,by rw [peso];omega⟩
  | succ d ih =>
    by_cases e : w=peso (d+1) x
    · exact ⟨d+1,by omega,x,u,rfl,e.symm⟩
    rw [peso] at a e
    obtain ⟨i,l,z,v,g⟩ := ih (x:=T x) (by unfold T;split <;> omega) (by omega)
    exact ⟨i,by omega,z,v,by rwa [iterar]⟩

theorem completa (u : x%3≠0) (g : Trazo d w x y) (t : d≤D) :
    ∃ z, z%3≠0 ∧ Trazo D w z y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le t
  have a := junta (dobles k x) g
  rw [zero_add,add_comm k] at a
  exact ⟨_,CodexBPasoTernario.unidad _ u k,a⟩

theorem ultimo (g : Bloque x y d a) (b : w≤a) (t : 35≤D) :
    ∃ z, z%3≠0 ∧ Acotado D w z y (4*coste) := by
  obtain ⟨u,h,_,_,l⟩ := g
  obtain ⟨i,e,z,p,q⟩ := quita (w:=w) (d:=d) u (by rw [h.2];exact b)
  rw [h.1] at q
  obtain ⟨v,j,r⟩ := completa p q (by omega : i≤D)
  have m := peso_le x d
  rw [h.2] at m
  exact ⟨v,j,simple r ((Nat.pow_le_pow_right (by decide : 0<3) (by omega : w≤35)).trans
    (Nat.le_mul_of_pos_left _ (by decide)))⟩

theorem rellena (g : Bloque x y d a) :
    ∃ z k, z%3≠0 ∧ 2*a≤k ∧ 3*k≤7*a ∧ Acotado k a z y coste := by
  obtain ⟨u,h,_,f,l⟩ := g
  obtain ⟨z,q,v⟩ := completa u h (le_max_left d (2*a))
  have p := peso_le x d
  rw [h.2] at p
  exact ⟨z,_,q,le_max_right ..,by omega,simple v (Nat.pow_le_pow_right (by decide) (by omega))⟩

end CodexBAjustarLaDuracionDelBloqueInverso
#print axioms CodexBAjustarLaDuracionDelBloqueInverso.quita
#print axioms CodexBAjustarLaDuracionDelBloqueInverso.completa
#print axioms CodexBAjustarLaDuracionDelBloqueInverso.ultimo
#print axioms CodexBAjustarLaDuracionDelBloqueInverso.rellena
