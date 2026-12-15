/- En una terna, atravesar el primer par sólo aporta la posibilidad
   del reloj cero al centro. La pendiente la excluye desde dos impares
   si la familia carece de profundidad uniforme. -/
import ArbolFinito
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 2700000
attribute [local irreducible] iterar peso T

def RelojCero (n h : Nat) := iterar h n<n ∧ 3^(peso h n+2)≤9*2^h

theorem cierraPar {n h z : Nat} (p : 0<n)
    (e : iterar h n+1=3*z) (o : z%2=1) :
    Directa n (h+1) ↔ Directa n h ∨ RelojCero n (h+1) := by
  have v : 2*T (iterar h n)=iterar h n := by
    unfold T; split <;> omega
  have w : peso (h+1) n=peso h n := by rw [(ultimo h n).2]; omega
  constructor
  · intro d
    obtain ⟨m,j,mp,l,q,u,g⟩ := (directaListo p _).mp d
    cases j with
    | zero =>
      rw [show peso 0 m=0 by simp [peso],Nat.sub_zero,Nat.pow_zero,Nat.one_mul] at g
      rw [show iterar 0 m=m by simp [iterar]] at q
      exact Or.inr ⟨by omega,g⟩
    | succ j =>
      rw [(ultimo j m).1,(ultimo h n).1] at q
      rw [(ultimo j m).2,w] at u g
      rcases marcha (iterar j m) with ⟨a,b⟩|⟨a,b⟩
      · rw [a,Nat.add_zero (peso j m),Nat.pow_succ',Nat.mul_assoc,Nat.pow_succ 2 h] at g
        exact Or.inl (daDirecta ⟨m,j,mp,l,by omega,by omega,by omega⟩)
      · omega
  · rintro (d|⟨l,g⟩)
    · exact avanza d 1
    · exact daDirecta ⟨_,0,iterarPos p _,l,by simp [iterar],by simp [peso],by simpa [peso] using g⟩

theorem bordeTerna {n H a z : Nat} (p : 0<n)
    (e : iterar H n+1=2^a*(3*z)) (o : z%2=1) :
    Directa n (H+a+1) ↔ Directa n (H+a) ∨ RelojCero n (H+a+1) := by
  have t := unos e
  rw [←Salidas.sumar, Nat.mul_left_comm] at t
  exact cierraPar p t (by rw [Nat.mul_mod,imparTres,o])

theorem sinCeroTerna {n H a z : Nat} (e : iterar H n+1=2^a*(3*z)) (o : z%2=1)
    (g : 9*2^H≤3^(peso H n+2)) (l : 2≤a) : ¬ RelojCero n (H+a+1) := by
  rintro ⟨_,c⟩
  have v := unos e
  rw [←Salidas.sumar,Nat.mul_left_comm] at v
  have u : (3^a*z)%2=1 := by rw [Nat.mul_mod,imparTres,o]
  rw [(ultimo (H+a) n).2,show iterar (H+a) n%2=0 by omega,Nat.add_zero,sumaPesos,
      pesoUnos (show 2^a ∣ iterar H n+1 from ⟨_,e⟩),
      show peso H n+a+2=peso H n+2+a by omega,Nat.pow_add 3 (peso H n+2),
      Nat.pow_succ 2 (H+a),Nat.pow_add 2 H,←Nat.mul_assoc,←Nat.mul_assoc] at c
  have d : 2^a*2<3^a := by
    have b := Nat.pow_le_pow_left (by decide : 2≤3) (a-2)
    have t := Nat.two_pow_pos (a-2)
    rw [show a=a-2+2 by omega,Nat.pow_add,Nat.pow_add 3]
    omega
  have f := Nat.mul_lt_mul_of_pos_left d (Nat.mul_pos (by decide : 0<9) (Nat.two_pow_pos H))
  rw [←Nat.mul_assoc] at f
  exact Nat.not_le_of_lt f (Nat.le_trans (Nat.mul_le_mul_right _ g) c)

#print axioms cierraPar
#print axioms bordeTerna
#print axioms sinCeroTerna
end RamaImpar
