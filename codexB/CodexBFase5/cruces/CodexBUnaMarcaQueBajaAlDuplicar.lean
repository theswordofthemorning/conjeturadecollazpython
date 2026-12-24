import CodexBElSaldoDeImparesAlLlegarAUno

/- Codex B · R583. El saldo y el logaritmo entero dan una marca que baja exactamente una unidad al duplicar. -/
namespace CodexBUnaMarcaQueBajaAlDuplicar
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBElMenorYLasDosCabeceras (llegada avanza paso_uno duplica)
open CodexBIdentidad (shortcut)
open CodexBLosTresLugaresDeUnaCandidata (DosRamas)
open CodexBElMargenQueSeMantieneAlDuplicar (Cerca)
open CodexBTodaEntradaAUnaEsUnaUveReal (genuina)
open CodexBUnaUveSinVecinosDeSuClaseEnNingunaEscala (Viva)
open CodexBElSaldoDeImparesAlLlegarAUno (altura valor saldo traza cruce)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


noncomputable def marca (x : ℕ) : ℤ := 9*altura x+Nat.log 2 (x^8)

theorem paso (u : LlegaA1 x) : altura x=2*((x%2:ℕ):ℤ)-1+altura (T x) := by
  simpa [saldo,iterar,peso] using traza u 1

theorem dos (v : LlegaA1 x) : LlegaA1 (2*x) ∧ altura (2*x)=altura x-1 := by
  have h : T (2*x)=x := by unfold T;split <;> omega
  have g := (paso_uno (2*x)).mpr (by rw [h];exact v)
  have t := paso g
  rw [h,show 2*x%2=0 by omega] at t
  exact ⟨g,by omega⟩

theorem impar (v : LlegaA1 x) (h : x%2=1) :
    LlegaA1 (T x) ∧ altura (T x)=altura x-1 := by
  have g := paso v
  rw [h] at g
  exact ⟨(paso_uno _).mp v,by omega⟩

theorem reloj (l : 0<x) (k : ℕ) : Nat.log 2 (2^k*x)=Nat.log 2 x+k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,mul_right_comm,Nat.log_mul_base (by decide) (by positivity),ih]
    omega

theorem duplica_marca (l : 0<x) (u : LlegaA1 x) : marca (2*x)=marca x-1 := by
  rw [marca,marca,(dos u).2,mul_pow,reloj (by positivity : 0<x^8)]
  omega

end CodexBUnaMarcaQueBajaAlDuplicar
#print axioms CodexBUnaMarcaQueBajaAlDuplicar.paso
#print axioms CodexBUnaMarcaQueBajaAlDuplicar.dos
#print axioms CodexBUnaMarcaQueBajaAlDuplicar.impar
#print axioms CodexBUnaMarcaQueBajaAlDuplicar.reloj
#print axioms CodexBUnaMarcaQueBajaAlDuplicar.duplica_marca
