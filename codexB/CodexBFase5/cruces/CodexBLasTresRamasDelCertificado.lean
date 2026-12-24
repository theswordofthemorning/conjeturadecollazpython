import CodexBLaPruebaDeUnBloqueInverso

/- Codex B · R604. Una partición ternaria finita de las dos clases de unidades da un certificado uniforme. -/
namespace CodexBLasTresRamasDelCertificado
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


inductive Tabla where
  | fin : ℕ → ℕ → Tabla
  | rama : Tabla → Tabla → Tabla → Tabla

def valida : Tabla → ℕ → ℕ → Bool
  | .fin x d,r,k => prueba r k x d
  | .rama a b c,r,k =>
    valida a r (k+1) && valida b (r+3^k) (k+1) && valida c (r+2*3^k) (k+1)

theorem correcta (s : Tabla) (h : valida s r k=true) (q : ℕ) :
    HayBloque (r+3^k*q) := by
  induction s generalizing r k q with
  | fin x d => exact prueba_bien (by simpa only [valida] using h : prueba r k x d=true) q
  | rama a b c ia ib ic =>
    simp only [valida,Bool.and_eq_true] at h
    rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with t|t|t
    · have u := ia h.1.1 (q/3)
      rw [pow_succ,mul_assoc,show 3*(q/3)=q by omega] at u
      exact u
    · have u := ib h.1.2 (q/3)
      rw [pow_succ,mul_assoc,add_assoc,
        show 3^k+3^k*(3*(q/3))=3^k*(1+3*(q/3)) by ring,
        show 1+3*(q/3)=q by omega] at u
      exact u
    have u := ic h.2 (q/3)
    rw [pow_succ,mul_assoc,add_assoc,mul_comm 2,←mul_add,show 2+3*(q/3)=q by omega] at u
    exact u

theorem todas (a b : Tabla) (p : valida a 1 1=true) (t : valida b 2 1=true)
    (h : y%3≠0) : HayBloque y := by
  by_cases r : y%3=1
  · convert correcta a p (y/3) using 1
    omega
  convert correcta b t (y/3) using 1
  omega

end CodexBLasTresRamasDelCertificado
#print axioms CodexBLasTresRamasDelCertificado.correcta
#print axioms CodexBLasTresRamasDelCertificado.todas
