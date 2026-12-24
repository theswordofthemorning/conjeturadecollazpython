import CodexBEligeLaDemoraDeUnaRuta

/- Codex B · R609. Truncar el punto de llegada a una de finitas cabeceras sin perder el prefijo deseado. -/
namespace CodexBUnPrefijoCortoParaRegularLaEscala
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Corte (K v q z : ℕ) :=
  0<q ∧ q<2^(K+1) ∧ z≤bits v ∧ bits v≤z+K ∧
    Ventana q z v ∧ (v=2^z*q ∨ K≤q)

theorem hay (a : 0<v) (K : ℕ) : ∃ q z, Corte K v q z := by
  have l := Nat.pow_log_le_self 2 a.ne'
  have h := Nat.lt_pow_succ_log_self (by decide : 1<2) v
  change 2^bits v≤v at l
  change v<2^(bits v+1) at h
  by_cases u : bits v≤K
  · exact ⟨v,0,a,h.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),by omega,
      by omega,by simp [Ventana],Or.inl (by simp)⟩
  obtain ⟨z,g⟩ := Nat.exists_eq_add_of_le (by omega : K≤bits v)
  rw [g,add_comm K,pow_add] at l
  rw [g,add_comm K,add_assoc,pow_add] at h
  let q := v/2^z
  have r : 2^K≤q := (Nat.le_div_iff_mul_le (by positivity : 0<2^z)).mpr
    (by rwa [mul_comm])
  have t : q<2^(K+1) := (Nat.div_lt_iff_lt_mul (by positivity : 0<2^z)).mpr
    (by rwa [mul_comm])
  have b : K<q := Nat.lt_of_lt_of_le Nat.lt_two_pow_self r
  refine ⟨q,z,by omega,t,by omega,by omega,?_,Or.inr b.le⟩
  refine ⟨Nat.mul_div_le _ _,?_⟩
  rw [Nat.mul_succ]
  unfold q
  have h1 := Nat.mod_add_div v (2^z)
  have h2 := Nat.mod_lt v (by positivity : 0<2^z)
  omega

theorem acerca (e : Corte (4*p+2) v q z)
    (l : (4*p+1)*3^w<2^k*q) (h : 2^k*q<(4*p+2)*3^w) :
    Ventana p (z+2) (2^k*v/3^w) := by
  have a := e.2.2.2.2.1
  have u := e.2.2.2.2.2
  have s : 2^k*(2^z*q)≤2^k*v := Nat.mul_le_mul_left _ a.1
  have r : 2^k*v≤2^z*((4*p+3)*3^w) := by
    rcases u with u|u
    · rw [u,mul_left_comm]
      exact Nat.mul_le_mul_left _ (h.le.trans (Nat.mul_le_mul_right _ (by omega)))
    have g : 2^k<3^w := Nat.lt_of_mul_lt_mul_right
      ((Nat.mul_le_mul_left (2^k) u).trans_lt (by rw [mul_comm (3^w)];exact h))
    apply (Nat.mul_le_mul_left (2^k) a.2.le).trans
    rw [mul_left_comm, Nat.mul_succ (2^k),show 4*p+3=4*p+2+1 by omega,Nat.succ_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add h.le g.le)
  constructor
  · apply (Nat.le_div_iff_mul_le (by positivity : 0<3^w)).mpr
    rw [mul_left_comm] at s
    apply le_trans _ ((Nat.mul_le_mul_left (2^z) l.le).trans s)
    rw [pow_add,show 2^z*2^2*p*3^w=2^z*(4*p*3^w) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0<3^w)).mpr
  apply r.trans_lt
  rw [pow_add,show 2^z*2^2*(p+1)*3^w=2^z*((4*p+4)*3^w) by ring]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)) (by positivity)

end CodexBUnPrefijoCortoParaRegularLaEscala
#print axioms CodexBUnPrefijoCortoParaRegularLaEscala.hay
#print axioms CodexBUnPrefijoCortoParaRegularLaEscala.acerca
