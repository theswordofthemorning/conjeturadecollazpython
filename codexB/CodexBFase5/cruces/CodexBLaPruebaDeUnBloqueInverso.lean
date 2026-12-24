import CodexBMasDeSieteDecimasDeLaLongitud

/- Codex B · R603. Un certificado de una sola clase ternaria comprueba un paso inverso de peso al menos tres séptimos en toda esa clase. -/
namespace CodexBLaPruebaDeUnBloqueInverso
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Bloque (x y d w : ℕ) : Prop :=
  x%3≠0 ∧ Trazo d w x y ∧ 0<w ∧ 3*d≤7*w ∧ d≤35

def HayBloque (y : ℕ) := ∃ x d w, Bloque x y d w

theorem eleva (l : w<k) (b : Bloque x r d w) (q : ℕ) :
    HayBloque (r+3^k*q) := by
  obtain ⟨u,⟨h,g⟩,t,s,a⟩ := b
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show w+1≤k by omega)
  let m := 3^(1+j)*q
  have v : 2^d*m%3=0 := by
    rw [show 2^d*m=3*(2^d*(3^j*q)) by unfold m;rw [pow_add];ring]
    exact Nat.mul_mod_right _ _
  have f := alzar d x m
  rw [h,g] at f
  refine ⟨x+2^d*m,d,w,?_,⟨?_,f.2⟩,t,s,a⟩
  · rwa [Nat.add_mod,v,add_zero,Nat.mod_mod]
  rw [f.1,show w+1+j=w+(1+j) by omega,pow_add]
  unfold m
  ring

def calcula : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,x,w => (x,w)
  | d+1,x,w => calcula d (T x) (w+x%2)

theorem calcula_bien (d x w : ℕ) : calcula d x w=(iterar d x,w+peso d x) := by
  induction d generalizing x w with
  | zero => simp [calcula,iterar,peso]
  | succ d ih => rw [calcula,ih,iterar,peso,add_assoc]

def prueba (r k x d : ℕ) : Bool :=
  let par := calcula d x 0
  decide (x%3≠0 ∧ par.1=r ∧ 0<par.2 ∧ par.2<k ∧ 3*d≤7*par.2 ∧ d≤35)

theorem prueba_bien (t : prueba r k x d=true) (q : ℕ) :
    HayBloque (r+3^k*q) := by
  simp only [prueba,calcula_bien,zero_add,decide_eq_true_eq] at t
  obtain ⟨u,s,h,l,v,a⟩ := t
  exact eleva l ⟨u,⟨s,rfl⟩,h,v,a⟩ q

end CodexBLaPruebaDeUnBloqueInverso
#print axioms CodexBLaPruebaDeUnBloqueInverso.eleva
#print axioms CodexBLaPruebaDeUnBloqueInverso.calcula_bien
#print axioms CodexBLaPruebaDeUnBloqueInverso.prueba_bien
