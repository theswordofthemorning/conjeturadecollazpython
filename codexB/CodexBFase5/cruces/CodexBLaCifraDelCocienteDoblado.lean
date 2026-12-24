import CodexBLaPrimeraLlegadaTieneHorario

/- Codex B · R614. Tras multiplicar por cuatro tercios varias veces, el logaritmo entero del cociente sigue recordando cada duplicación. -/
namespace CodexBLaCifraDelCocienteDoblado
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def cabeza (s v : ℕ) := (2^(2*s)*v)/3^s
def cifra (s v : ℕ) := bits (cabeza s v)

theorem limites (s v : ℕ) : v≤cabeza s v ∧ cabeza s v≤2^(2*s)*v := by
  refine ⟨(Nat.le_div_iff_mul_le (by positivity : 0<3^s)).mpr ?_,Nat.div_le_self ..⟩
  rw [pow_mul,mul_comm v]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)

theorem margen (s : ℕ) (p : 0<v) : bits v≤cifra s v ∧ cifra s v≤bits v+2*s := by
  have h := limites s v
  have a := Nat.log_mono_right (b:=2) h.2
  rw [reloj p] at a
  exact ⟨Nat.log_mono_right h.1,a⟩

theorem mono (s : ℕ) (h : x≤y) : cifra s x≤cifra s y :=
  Nat.log_mono_right (Nat.div_le_div_right (Nat.mul_le_mul_left _ h))

theorem doble (s : ℕ) (p : 0<v) : cifra s (2*v)=cifra s v+1 := by
  have b : 0<cabeza s v := p.trans_le (limites ..).1
  have h := (Nat.log_eq_iff (b:=2) (n:=cabeza s v) (.inr ⟨by decide,b.ne'⟩)).mp rfl
  have k : 0<cabeza s (2*v) := (show 0<2*v by omega).trans_le (limites ..).1
  apply (Nat.log_eq_iff (.inr ⟨by decide,k.ne'⟩)).mpr
  have i := (Nat.le_div_iff_mul_le (by positivity : 0<3^s)).mp h.1
  have j := (Nat.div_lt_iff_lt_mul (by positivity : 0<3^s)).mp h.2
  unfold cifra bits
  constructor
  · apply (Nat.le_div_iff_mul_le (by positivity : 0<3^s)).mpr
    rw [pow_succ]
    convert Nat.mul_le_mul_left 2 i using 1 <;> ring
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0<3^s)).mpr
  rw [pow_succ]
  convert Nat.mul_lt_mul_of_pos_left j (by decide : 0<2) using 1 <;> ring

theorem paso (s : ℕ) (p : 0<v) :
    cifra s v+v%2≤1+cifra s (T v) ∧ 1+cifra s (T v)≤cifra s v+2*(v%2) := by
  by_cases e : v%2=0
  · have a : 0<T v ∧ 2*T v=v := by unfold T;split <;> omega
    have z := doble s a.1
    rw [a.2] at z
    omega
  have a : v≤T v ∧ T v≤2*v := by unfold T;split <;> omega
  have i := mono s a.1
  have j := mono s a.2
  rw [doble s p] at j
  omega

end CodexBLaCifraDelCocienteDoblado
#print axioms CodexBLaCifraDelCocienteDoblado.limites
#print axioms CodexBLaCifraDelCocienteDoblado.margen
#print axioms CodexBLaCifraDelCocienteDoblado.mono
#print axioms CodexBLaCifraDelCocienteDoblado.doble
#print axioms CodexBLaCifraDelCocienteDoblado.paso
