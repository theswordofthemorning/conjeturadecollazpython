/- Descartar una visita por el residuo ternario y el presupuesto.
   Los pesos y relojes de origen y visitante pueden ser diferentes. -/
import CuentaBloque
import RigidezAncla
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 3000000
attribute [local irreducible] iterar peso T

def seco : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_,_,_ => false
  | k+1,y,g,e,L,R =>
    g != 0 && decide (R<L) && (y%3==0 ||
      ((e==0 || seco k (2*y) g (e-1) (2*L) R) &&
       (y%3 != 2 || seco k ((2*y-1)/3) (g-1) e (2*L) (3*R))))

theorem secoCorrecto {k y g e L R m j t : Nat} (c : seco k y g e L R=true)
    (h : iterar j m=y+3^g*t) (a : j≤peso j m+e)
    (b : 2^j*L≤3^(peso j m)*R) : False := by
  induction k generalizing y g e L R j t with
  | zero => simp [seco] at c
  | succ k ih =>
    rw [seco] at c
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at c
    obtain ⟨⟨u,l⟩,v⟩ := c
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    have p : 0<peso j m := by
      by_cases z : peso j m=0
      · rw [z,Nat.pow_zero,Nat.one_mul] at b
        have := Nat.le_mul_of_pos_left L (Nat.two_pow_pos j)
        omega
      · omega
    rcases v with z|⟨par,impar⟩
    · have := sinTres p; omega
    cases j with
    | zero => simp [peso] at p
    | succ j =>
      rw [(ultimo j m).1] at h
      rw [(ultimo j m).2] at a b
      rw [Nat.pow_succ,Nat.mul_assoc] at b
      rcases marcha (iterar j m) with ⟨f,l⟩|⟨f,l⟩
      · rw [f,Nat.add_zero (peso j m)] at b
        have := cantidad j m
        apply ih (t:=2*t) (par.resolve_left (by omega)) _ (by omega) b
        rw [Nat.pow_succ',Nat.mul_left_comm (3*3^r) 2,Nat.mul_assoc 3]
        omega
      · rw [f,Nat.pow_succ 3 (peso j m),Nat.mul_assoc (3^peso j m)] at b
        have t1 := impar.resolve_left (by omega)
        rw [Nat.succ_eq_add_one,Nat.add_sub_cancel] at t1
        apply ih (t:=2*t) t1 _ (by omega) b
        rw [Nat.mul_left_comm  _ 2]; omega

#print axioms secoCorrecto
end RamaImpar
