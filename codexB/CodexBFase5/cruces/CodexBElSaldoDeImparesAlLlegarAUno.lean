import CodexBUnSoloVecinoAlBorrarTritos

/- Codex B · R582. El saldo impares menos pares es independiente de la fecha elegida de llegada a uno. -/
namespace CodexBElSaldoDeImparesAlLlegarAUno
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def saldo (d x : ℕ) : ℤ := 2*(peso d x:ℤ)-d

theorem par (i : ℕ) : iterar (2*i) 1=1 ∧ peso (2*i) 1 = i := by
  induction i with
  | zero => simp [iterar,peso]
  | succ i ih =>
    rw [Nat.mul_succ,sumar,Cota.sumaPeso,ih.1,ih.2]
    exact ⟨by decide +kernel,by rw [show peso 2 1=1 by decide +kernel]⟩

theorem cita (v : LlegaA1 x) : ∃ d, iterar d x=1 := by
  obtain ⟨d,j,t⟩ := (shortcut ..).mp ((llega_a_1_iff _).mp v)
  refine ⟨d+j,?_⟩
  rw [sumar,t,←sumar,←two_mul,(par j).1]

theorem cero (h : iterar j 1=1) : saldo j 1=0 := by
  by_cases v : j%2=0
  · rw [show j=2*(j/2) by omega,saldo,(par _).2]
    omega
  rw [show j=2*(j/2)+1 by omega,sumar,(par _).1,show iterar 1 1=2 by decide +kernel] at h
  omega

theorem suma (d k x : ℕ) : saldo (d+k) x=saldo d x+saldo k (iterar d x) := by
  unfold saldo
  rw [Cota.sumaPeso]
  omega

theorem mismo (t : iterar d x=1) (u : iterar k x=1) (e : d≤k) :
    saldo d x=saldo k x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [sumar,t] at u
  rw [suma,t,cero u,add_zero]

noncomputable def altura (x : ℕ) : ℤ := by
  classical
  exact if v : LlegaA1 x then saldo (Nat.find (cita v)) x else 0

theorem valor (t : iterar d x=1) : altura x=saldo d x := by
  classical
  have v : LlegaA1 x := (llega_a_1_iff _).mpr ((shortcut ..).mpr ⟨d,0,by rw [t,iterar]⟩)
  rw [altura,dite_eq_left v]
  exact mismo (Nat.find_spec (cita v)) t (Nat.find_min' (cita v) t)

theorem traza (v : LlegaA1 x) (d : ℕ) :
    altura x=saldo d x+altura (iterar d x) := by
  obtain ⟨k,t⟩ := cita ((avanza x d).mp v)
  have e : iterar (d+k) x=1 := by rw [sumar,t]
  rw [valor e,suma,valor t]

theorem cruce (v : LlegaA1 y) (e : iterar d x = iterar k y) :
    LlegaA1 x ∧ altura x-altura y=saldo d x-saldo k y := by
  have a := (avanza y k).mp v
  rw [←e] at a
  have t := (avanza x d).mpr a
  exact ⟨t,by rw [traza t d,traza v k,e];ring⟩

end CodexBElSaldoDeImparesAlLlegarAUno
#print axioms CodexBElSaldoDeImparesAlLlegarAUno.par
#print axioms CodexBElSaldoDeImparesAlLlegarAUno.cita
#print axioms CodexBElSaldoDeImparesAlLlegarAUno.cero
#print axioms CodexBElSaldoDeImparesAlLlegarAUno.suma
#print axioms CodexBElSaldoDeImparesAlLlegarAUno.mismo
#print axioms CodexBElSaldoDeImparesAlLlegarAUno.valor
#print axioms CodexBElSaldoDeImparesAlLlegarAUno.traza
#print axioms CodexBElSaldoDeImparesAlLlegarAUno.cruce
