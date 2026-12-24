import CodexBAjustarLaDuracionDelBloqueInverso

/- Codex B · R622. Cada unidad tiene un origen unidad a cualquier fecha de al menos siete tercios del peso más treinta y cinco. -/
namespace CodexBUnDestinoExactoEnSieteTercios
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem exacto (g : y%3≠0) (a : 7*w+105≤3*d) :
    ∃ x, x%3≠0 ∧ Acotado d w x y (4*coste) := by
  induction w using Nat.strong_induction_on generalizing y d with
  | h w ih =>
    obtain ⟨p,i,b,h⟩ := inverso g
    rcases le_or_gt w b with z|z
    · exact ultimo h z (by omega)
    obtain ⟨v,k,u,l,j,r⟩ := rellena h
    have q := h.2.2.1
    obtain ⟨x,f,s⟩ := ih (w-b) (by omega) u (by omega : 7*(w-b)+105≤3*(d-k))
    have c := compone s r (guarda q l coste)
    rw [Nat.sub_add_cancel (by omega : k≤d),Nat.sub_add_cancel z.le] at c
    exact ⟨x,f,c⟩

theorem multiplica (g : y%3≠0) (a : 7*w+105≤3*d) :
    ∃ x, x%3≠0 ∧ Trazo d w x y ∧ 3^w*x≤2^d*y ∧ 2^d*y≤3^w*x+2^d*(4*coste) ∧
      ∀ j, Trazo d w (x+2^d*j) (y+3^w*j) := by
  obtain ⟨x,h,e,l⟩ := exacto g a
  have b := (intervalo x d).1
  rw [e.1,e.2] at b
  refine ⟨x,h,e,b,l,fun j=>?_⟩
  have t := alzar d x j
  rwa [e.1,e.2] at t

end CodexBUnDestinoExactoEnSieteTercios
#print axioms CodexBUnDestinoExactoEnSieteTercios.exacto
#print axioms CodexBUnDestinoExactoEnSieteTercios.multiplica
