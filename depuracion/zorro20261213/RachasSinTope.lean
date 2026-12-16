/- Desvíos desde una racha impar. F es la magnitud del atajo en negativos. -/
import RamaFinal
import PuenteFases

namespace RachasSinTope
open Salidas PuenteFases
set_option maxHeartbeats 1400000

structure Primera (z s r : Nat) : Prop where
  positiva : 0<z
  llega : referencia (s+r) z=1
  pesoExacto : peso (s+r) z=s
  antes : ∀ i, i<s+r → referencia i z≠1

theorem cota (j z : Nat) (p : 0<z) :
    peso j z≤j ∧ z≤2^(j-peso j z)*referencia j z := by
  induction j generalizing z with
  | zero => simp [peso,referencia]
  | succ j ih =>
    have f : 0<F z := by unfold F; split <;> omega
    obtain ⟨a,b⟩ := ih (F z) f
    rw [peso,referencia]
    rcases Nat.mod_two_eq_zero_or_one z with h|h
    · rw [h,Nat.add_zero,show j+1-peso j (F z)=j-peso j (F z)+1 by omega,
          Nat.pow_succ',Nat.mul_assoc]
      have : z=2*F z := by unfold F; split <;> omega
      omega
    · rw [h,Nat.add_sub_add_right]
      have : z≤F z := by unfold F; split <;> omega
      omega

theorem pequena {z s r : Nat} (p : Primera z s r) : z≤2^r := by
  have a := (cota (s+r) z p.positiva).2
  rwa [p.pesoExacto,p.llega,Nat.add_sub_cancel_left,Nat.mul_one] at a

theorem unica {z s r t b : Nat} (p : Primera z s r) (q : Primera z t b) :
    s=t ∧ r=b := by
  have a : ¬s+r<t+b := fun h => q.antes _ h p.llega
  have c : ¬t+b<s+r := fun h => p.antes _ h q.llega
  have e := p.pesoExacto
  rw [show s+r=t+b by omega,q.pesoExacto] at e
  omega

-- x y z son las dos magnitudes sumadas antes de deshacer el último paso.
-- Si se quita un par, el término negativo se duplica.
theorem par {x z : Nat} (hz : 0<z) :
    2*x+2*z=2*(x+z) ∧ F (2*z)=z ∧ 1<2*z := by
  unfold F
  split <;> omega

-- Si se quita un impar, el coeficiente pierde un factor tres.
theorem impar {x z u v : Nat} (hz : 1<z) (a : 3*u+1=2*x) (b : 3*v=2*z+1) :
    3*(u+v)=2*(x+z) ∧ F v=z ∧ v%2=1 ∧ 1<v := by
  unfold F
  split <;> omega

theorem existe {x z u q : Nat} (a : 3*u+1=2*x) (d : x+z=3*q) :
    ∃ v, 3*v=2*z+1 := ⟨(2*z+1)/3,by omega⟩

theorem traslada {z s r y x q : Nat} (p : Primera z s r)
    (a : x+z=2^r*(y+1)) (b : y+1=2^s*q) :
    iterar (s+r) x + 1 = 3^s*q := by
  rw [b,← Nat.mul_assoc,← Nat.pow_add,Nat.add_comm r] at a
  have e := traslado (s+r) x z q p.positiva a
  rwa [p.llega,p.pesoExacto] at e

theorem longitud : (5:Nat)^88*2^23<6^88 := by decide +kernel

#print axioms pequena
#print axioms unica
#print axioms par
#print axioms impar
#print axioms existe
#print axioms traslada
#print axioms longitud
end RachasSinTope
