import CodexBDeCualquierPadreACualquiera
import CodexBUnImparNoBasta
import CodexBCorteDiecisiete

/- Codex B · Optimalidad de 28 si se exige llegar a la primera
   imagen de un viajero menor sin haber descendido en la cita. -/
namespace CodexBVeintiochoNecesario
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBArranque (Padre P)
open CodexBEncuentroDieciseis (viajero en)
open CodexBNudoDeV (En cuatro)
open CodexBCorteDiecisiete (cinco)
open CodexBOncePasosDeV (peso_maximo)
open CodexBUnImparNoBasta (pares)
open CodexBDeCualquierPadreACualquiera (todos)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y d r n : ℕ}

theorem dieciseis (h : 65536∣y+1) : 65535≤y ∧ peso 16 y=16 := by
  obtain ⟨m,e⟩ := h
  cases m with
  | zero => omega
  | succ k =>
    exact ⟨by omega,by rw [show y=2^16*(k+1)-1 by omega];exact (CodexBTestigoPrecio.unos _ _).2⟩

theorem antes (h : peso 16 y=16) (l : d≤16) : peso d y=d := by
  have v := CodexBTrazo.cota d y
  have b := CodexBTrazo.cota (16-d) (iterar d y)
  have g := Cota.sumaPeso d (16-d) y
  rw [Nat.add_sub_of_le l] at g;omega

theorem despues (h : peso 16 y=16) (l : 16≤d) : 16≤peso d y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Cota.sumaPeso,h];omega

theorem muy_alto (l : 0<d) (m : d≤24) (a : peso 16 y=16) :
    3*y≤2*iterar d y := by
  have c := BasesPadres.cota d y
  have g : 3*2^d≤2*3^peso d y := by
    rcases le_or_gt d 16 with b|b
    · rw [antes a b]
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
      have v := Nat.pow_le_pow_left (by decide : 2≤3) k
      rw [pow_succ,pow_succ];omega
    have v := Nat.pow_le_pow_right (by decide : 0<2) m
    have w := Nat.pow_le_pow_right (by decide : 0<3) (despues a b.le)
    omega
  have t := Nat.mul_le_mul_right y g
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^d by positivity)
  rw [mul_left_comm (2^d) 3,mul_left_comm (2^d) 2]
  rw [mul_assoc,mul_assoc 2] at t
  exact t.trans (Nat.mul_le_mul_left _ c)

theorem cota (u : 65536∣y+1) (p : viajero x) (q : viajero y) (b : x<y)
    (c : y≤ iterar d y) (e : iterar d y=T x) : 28≤d := by
  obtain ⟨m,a⟩ := dieciseis u
  have t : 2*iterar d y=3*x+1 := by
    have v := cuatro (en p)
    rw [e,T,ite_eq_right (by omega)]
    omega
  have l : 0<d := by
    by_contra! g
    have h := (CodexBArranque.rasgo (CodexBPadresAltos.todas (en q).1)).2.1
    rw [show d=0 by omega,iterar] at t
    omega
  have w : 25≤d := by by_contra! g;have := muy_alto l (by omega) a;omega
  by_contra! h
  have low := BasesPadres.cota d y
  have high := RelojPar.altos d y
  have f := despues a (by omega : 16≤d)
  interval_cases d
  · have g : peso 25 y=16 := by
      by_contra! g
      have v := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 17≤peso 25 y)
      have := (Nat.mul_le_mul_right y v).trans low
      omega
    rw [show 25=16+9 by rfl,Cota.sumaPeso,a] at g
    have v := pares (by omega : peso 9 (iterar 16 y)=0)
    have i := peso_maximo a
    rw [show 25=16+9 by rfl,sumar] at t
    omega
  · by_cases g : 17≤peso 26 y
    · have v := Nat.pow_le_pow_right (by decide : 0<3) g
      have := (Nat.mul_le_mul_right y v).trans low
      omega
    rw [show peso 26 y=16 by omega] at high;omega
  by_cases g : 18≤peso 27 y
  · have v := Nat.pow_le_pow_right (by decide : 0<3) g
    have := (Nat.mul_le_mul_right y v).trans low
    omega
  rcases show peso 27 y=16 ∨ peso 27 y=17 by omega with i|i <;> rw [i] at high <;> omega

theorem cinco_padres (h : cinco r) (n : ℕ) (p : viajero x) (b : x<P r n)
    (c : P r n≤ iterar d (P r n)) (e : iterar d (P r n)=T x) : 28≤d := by
  apply cota _ p (CodexBCorteDiecisiete.todos h n).1 b c e
  unfold P
  rcases h with rfl|rfl|rfl|rfl|rfl <;> omega

end CodexBVeintiochoNecesario
#print axioms CodexBVeintiochoNecesario.cota
#print axioms CodexBVeintiochoNecesario.cinco_padres
