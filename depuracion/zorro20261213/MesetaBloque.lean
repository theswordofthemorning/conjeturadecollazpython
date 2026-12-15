/- Si se mantienen las cuatro paridades del bloque, un número finito
   de cortes iniciales basta para detectar las tres visitas. -/
import PosicionBloque
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 3200000
attribute [local irreducible] iterar peso T

def EscalaBloque (B K : Nat) := 2^(3*K)*3^(B+K+2)*92<11*3^(3*K)

theorem escalaPosterior {B K E : Nat} (a : EscalaBloque B K) (l : K≤E) :
    EscalaBloque B E := by
  induction l with
  | refl => exact a
  | @step E _ ih =>
    unfold EscalaBloque at *
    rw [show 3*(E+1)=3*E+3 by omega,Nat.pow_add 2 _ 3,Nat.pow_add 3 (3*E) 3,
        show B+(E+1)+2=B+E+2+1 by omega,Nat.pow_add 3 _ 1,
        show 2^(3*E)*2^3*(3^(B+E+2)*3^1)*92=2^(3*E)*3^(B+E+2)*92*24 by
          rw [show (24:Nat)=2^3*3^1 by decide]; ac_rfl]
    omega

theorem siguienteBloque {n H E i : Nat} (a : i<4)
    (b : EscalaBloque (H-peso H n) E)
    (r : 2^(4*(E+1)) ∣ 11*(iterar H n+1)+27)
    (g : Falla n (H+(4*E+i))) : Falla n (H+(4*E+i+1)) := by
  obtain ⟨f,d,p,v⟩ := dentroBloque a r
  have l := cantidad H n
  rw [←Nat.add_assoc]
  apply regresaBloque (c:=3*E) (d:=d) _ g
  rw [Nat.add_assoc H,Nat.add_assoc (4*E),sumaPesos,f,Salidas.sumar]
  refine ⟨by omega,p,v,?_⟩
  rwa [show H+(4*E+(i+1))-(peso H n+(3*E+i))+1=H-peso H n+E+2 by omega]

theorem mesetaBloque {n H K E : Nat} (a : EscalaBloque (H-peso H n) K)
    (r : 2^(4*E) ∣ 11*(iterar H n+1)+27)
    (g : Falla n (H+4*K)) (h : Nat) (k : 4*K≤h) (l : h≤4*E) :
    Falla n (H+h) := by
  induction k with
  | refl => exact g
  | @step h k ih =>
    have f := ih (by omega)
    change 4*K≤h at k
    have b := escalaPosterior a (by omega : K≤h/4)
    have v := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 4*(h/4+1)≤4*E by omega)) r
    have t := siguienteBloque (show h%4<4 by omega) b v
    rw [show 4*(h/4)+h%4=h by omega] at t
    exact t f

theorem ochentaCuatro {B : Nat} (l : B≤5) : EscalaBloque B 84 := by
  have v : EscalaBloque 5 84 := by unfold EscalaBloque; decide +kernel
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (show B+84+2≤5+84+2 by omega)))) v

#print axioms escalaPosterior
#print axioms siguienteBloque
#print axioms mesetaBloque
#print axioms ochentaCuatro
end RamaImpar
