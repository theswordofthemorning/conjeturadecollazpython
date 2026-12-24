import CodexBDosPotenciasCasiIguales

/- Codex B · R506. Dos escalas con razón mayor que uno se cruzan. Los productos del paso anterior limitan cuánto pueden pasarse. -/
namespace CodexBElPrimerCruceDeLaEscala
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBEncuentroDieciseis (viajero grande)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm LlegaA1 llega_a_1_iff Collatz)
open CodexBLaFilaDeLosDieciocho (pico Acierta Desde)
open CodexBHayTramosLimpiosDeCualquierLargo (Tramo)
open CodexBFilasEnteras (cada)
open CodexBHojaFija (claseDe)
open CodexBSincronia (Coinciden)
open CodexBTodasLasClasesEnCadaLinea (linea color bloque tramo cualquiera positiva)
open CodexBUnSoloColorQueSeProlongue (todos extiende incompatible despues)
open CodexBElPuenteEntreTresUves (vertice visible)
open CodexBTrazo (Trazo)
open CodexBTamanoSocio (limites)
open CodexBDosPotenciasCasiIguales (cerca)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2350000


theorem aumenta (g : a<b) (n : ℕ) : n*a^n≤a*b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    calc
      (n+1)*(a^n*a) = n*a^n*a + a^n*a := by ring
      _ ≤ a*b^n*a + b^n*a := Nat.add_le_add (Nat.mul_le_mul_right a ih)
        (Nat.mul_le_mul_right a (Nat.pow_le_pow_left g.le n))
      _ = a*b^n*(a+1) := by ring
      _ ≤ a*b^n*b := Nat.mul_le_mul_left _ g
      _ = a*(b^n*b) := by ring

theorem sube (p : 0<a) (g : a<b) (q : 0<y) (x : ℕ) :
    ∃ n : ℕ, x*a^n<y*b^n := by
  let n := x*a+1
  have f : (x*a)*a^n<n*a^n :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (x*a)) (pow_pos p n)
  have h := f.trans_le (aumenta g n)
  refine ⟨n,lt_of_lt_of_le ?_ (Nat.le_mul_of_pos_left _ q)⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=a)
  convert h using 1;ring

theorem cruza (p : 0<a) (g : a<b) (q : 0<y) (l : y≤x) :
    ∃ n : ℕ, x*a^n<y*b^n ∧ y*b^n*a≤x*a^n*b := by
  have h := sube p g q x
  have f := Nat.find_spec h
  cases e : Nat.find h with
  | zero => rw [e,pow_zero,pow_zero,mul_one,mul_one] at f;omega
  | succ n =>
    have w := le_of_not_gt (Nat.find_min h (show n<Nat.find h by omega))
    rw [e] at f
    refine ⟨n+1,f,?_⟩
    rw [pow_succ,pow_succ]
    have t := Nat.mul_le_mul_right (a*b) w
    convert t using 1 <;> ring

end CodexBElPrimerCruceDeLaEscala
#print axioms CodexBElPrimerCruceDeLaEscala.aumenta
#print axioms CodexBElPrimerCruceDeLaEscala.sube
#print axioms CodexBElPrimerCruceDeLaEscala.cruza
