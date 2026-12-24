import CodexBElRestoDeUnaRutaInversa

/- Codex B · R607. La diferencia entre pasos y pérdida de longitud aumenta de uno a setenta por bloque. El gasto en cifras queda acotado. -/
namespace CodexBLaDemoraSobreElLogaritmo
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


abbrev bits (v : ℕ) := Nat.log 2 v

theorem avance (a : 0<x) (b : 0<y) (f : iterar d x=y) :
    bits x+peso d x≤bits y+d ∧ bits y≤bits x+d := by
  have s := (intervalo x d).1
  rw [f] at s
  have t := (Nat.mul_le_mul_right x
    (Nat.pow_le_pow_left (by decide : 2≤3) (peso d x))).trans s
  have r := domina x d
  rw [f] at r
  have l := Nat.log_mono_right (b:=2) t
  have g := Nat.log_mono_right (b:=2) r
  rw [reloj a,reloj b] at l
  rw [reloj a] at g
  exact ⟨l,g⟩

theorem precisa (a : 0<x) (f : iterar d x=y) :
    19*peso d x+12*bits x<12*d+12*(bits y+1) := by
  have s := (intervalo x d).1
  rw [f] at s
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  calc
    2^(19*peso d x+12*bits x) = (2^19)^peso d x*(2^bits x)^12 := by
      rw [pow_add,pow_mul,mul_comm 12,pow_mul]
    _ ≤ (3^12)^peso d x*x^12 := Nat.mul_le_mul
      (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 a.ne') _)
    _ = (3^peso d x*x)^12 := by rw [mul_pow,←pow_mul,←pow_mul,mul_comm 12]
    _ ≤ (2^d*y)^12 := Nat.pow_le_pow_left s _
    _ < (2^d*2^(bits y+1))^12 := (Nat.pow_lt_pow_iff_left (by decide : 12≠0)).mpr
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide : 1<2) y) (by positivity))
    _ = _ := by rw [←pow_add,←pow_mul];ring_nf

def demora (u v t : ℕ) : ℕ := t+bits u-bits v

theorem cabe (g : Ruta u v t) : 19*bits v≤9*demora u v t+19*bits u+27 := by
  have a := g.unidad
  have z := precisa (by omega : 0<v) g.llega
  have b := g.total
  unfold demora
  omega

theorem sube (p : 0<u) (g : Ruta u v t) :
    ∃ x n, Ruta u x n ∧ demora u v t<demora u x n ∧ demora u x n≤demora u v t+70 := by
  obtain ⟨x,d,w,b⟩ := inverso g.unidad
  have s := g.unidad
  have a := b.1
  have z := avance (by omega : 0<x) (by omega : 0<v) b.2.1.1
  have r := avance (by omega : 0<v) p g.llega
  rw [b.2.1.2] at z
  have h := b.2.2.1
  have l := b.2.2.2.2
  exact ⟨x,d+t,extiende g b,by unfold demora;omega⟩

end CodexBLaDemoraSobreElLogaritmo
#print axioms CodexBLaDemoraSobreElLogaritmo.avance
#print axioms CodexBLaDemoraSobreElLogaritmo.precisa
#print axioms CodexBLaDemoraSobreElLogaritmo.cabe
#print axioms CodexBLaDemoraSobreElLogaritmo.sube
