import CodexBUnPasoDeErrorSeAbsorbeEnLaEscala

/- Codex B · R620. El error de una cadena de bloques se puede expresar en unidades del destino y componer sin sumar todos los máximos. -/
namespace CodexBUnErrorAbsolutoAlRetroceder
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Acotado (d w x y R : ℕ) := Trazo d w x y ∧ 2^d*y≤3^w*x+2^d*R

theorem simple (t : Trazo d w x y) (l : 3^w≤R) : Acotado d w x y R := by
  have r := (intervalo x d).2
  rw [t.1,t.2,mul_add,mul_comm (3^w) (2^d)] at r
  exact ⟨t,r.le.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _)⟩

theorem compone (p : Acotado d w x y R) (t : Acotado k a y z H)
    (l : 3^a*R+2^k*H≤2^k*C) : Acotado (d+k) (w+a) x z C := by
  refine ⟨junta p.1 t.1,?_⟩
  calc
    _ = 2^d*(2^k*z) := by rw [pow_add,mul_assoc]
    _ ≤ 2^d*(3^a*y+2^k*H) := Nat.mul_le_mul_left _ t.2
    _ = 3^a*(2^d*y)+2^d*(2^k*H) := by ring
    _ ≤ 3^a*(3^w*x+2^d*R)+2^d*(2^k*H) := Nat.add_le_add_right (Nat.mul_le_mul_left _ p.2) _
    _ = 3^(w+a)*x+2^d*(3^a*R+2^k*H) := by rw [pow_add];ring
    _ ≤ 3^(w+a)*x+2^d*(2^k*C) := Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _
    _ = _ := by rw [pow_add 2,mul_assoc (2^d)]

abbrev coste : ℕ := 3^35

theorem cuarto (p : 0<w) (t : 2*w≤d) : 4*3^w≤3*2^d := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [pow_add,pow_one]
  calc
    _ = 3*(4*3^u) := by ring
    _ ≤ 3*(4*4^u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
    _ = 3*2^(2*(1+u)) := by rw [pow_mul,pow_add];ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) t)

theorem guarda (p : 0<w) (t : 2*w≤d) (R : ℕ) :
    3^w*(4*R)+2^d*R≤2^d*(4*R) := by
  have a := Nat.mul_le_mul_right R (cuarto p t)
  convert Nat.add_le_add_right a (2^d*R) using 1 <;> ring

end CodexBUnErrorAbsolutoAlRetroceder
#print axioms CodexBUnErrorAbsolutoAlRetroceder.simple
#print axioms CodexBUnErrorAbsolutoAlRetroceder.compone
#print axioms CodexBUnErrorAbsolutoAlRetroceder.cuarto
#print axioms CodexBUnErrorAbsolutoAlRetroceder.guarda
