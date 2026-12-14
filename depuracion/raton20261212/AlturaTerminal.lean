/- Potencias de dieciséis en las clases módulo 15 por potencia de tres. -/
import Copa
namespace Altura
open Salidas Copa

theorem vuelta (k : Nat) : ∃ a, 16^(3^k)=1+15*3^k*(3*a+1) := by
  induction k with
  | zero => exact ⟨0,by decide⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih
    let u := 3*a+1
    refine ⟨a+5*3^k*u*u+25*3^k*3^k*u*u*u,?_⟩
    rw [Nat.pow_succ 3 k,Nat.pow_mul,show ∀ x : Nat, x^3=x*x*x by
      intro x; rw [show 3=2+1 by decide,Nat.pow_succ,Nat.pow_two],ha]
    unfold u
    grind

theorem avanzar (i w k a t M : Nat) (ht : 16^i*w=M+15*3^k*t)
    (ha : 16^(3^k)=1+15*3^k*(3*a+1)) :
    16^(3^k+i)*w=M+15*3^k*(t+(3*a+1)*(16^i*w)) := by
  rw [Nat.pow_add, Nat.mul_assoc, ha, Nat.add_mul, Nat.one_mul,
      Nat.mul_assoc (15*3^k), Nat.mul_add (15*3^k), ←Nat.add_assoc,ht]

theorem levantar (k M : Nat) (hm : M%3≠0) :
    ∃ i t, 0<i ∧ 16^i*(M%15)=M+15*3^k*t := by
  let w := M%15
  have hw : 0<w := by unfold w; omega
  induction k with
  | zero =>
    have h0 : M < 16^M*w :=
      Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=M))
        (Nat.le_trans (Nat.pow_le_pow_left (by decide) M) (Nat.le_mul_of_pos_right _ hw))
    have h1 : 16^M*w%15=w := by
      rw [Nat.mul_mod,Nat.pow_mod]; simp [w]
    refine ⟨M,(16^M*w-M)/15,by omega,?_⟩
    change 16^M*w=M+15*1*((16^M*w-M)/15)
    unfold w at *
    omega
  | succ k ih =>
    obtain ⟨i,t,hi,ht⟩ := ih
    obtain ⟨a,ha⟩ := vuelta k
    let d := (3*a+1)*(16^i*w)
    let e := (3*a+1)*(16^(3^k+i)*w)
    have hd : d%3=w%3 := by
      unfold d
      rw [Nat.mul_mod, Nat.mul_mod (16^i), Nat.pow_mod,show (3*a+1)%3=1 by omega]
      simp
    have he : e%3=w%3 := by
      unfold e
      rw [Nat.mul_mod,Nat.mul_mod (16^(3^k+i)),Nat.pow_mod,show (3*a+1)%3=1 by omega]
      simp
    have h1 := avanzar _ _ _ _ _ _ ht ha
    have h2 := avanzar _ _ _ _ _ _ h1 ha
    have pasar (j s : Nat) (hj : 0<j) (hg : 16^j*w=M+15*3^k*s) (hs : s%3=0) :
        ∃ i t, 0<i ∧ 16^i*(M%15)=M+15*3^(k+1)*t := by
      refine ⟨j,s/3,hj,?_⟩
      rw [Nat.pow_succ 3 k,←Nat.mul_assoc 15,Nat.mul_assoc (15*3^k),show 3*(s/3)=s by omega]
      exact hg
    have hw3 : w%3≠0 := by unfold w; omega
    have hk : 0<3^k := Nat.pow_pos (by decide)
    by_cases h0 : t%3=0
    · exact pasar _ _ hi ht h0
    by_cases h3 : (t+d)%3=0
    · exact pasar (3^k+i) (t+d) (by omega) h1 h3
    exact pasar (3^k+(3^k+i)) (t+d+e) (by omega) h2 (by
      rcases (show w%3=1 ∨ w%3=2 by omega) with hew|hew <;> omega)

#print axioms levantar

theorem semillas (m : Nat) (hm : m%3≠0) : Llega (m%15) := by
  have h : ∀ r : Fin 15, r.val%3≠0 →
      iterar 32 r.val=1 ∨ iterar 33 r.val=1 := by decide +kernel
  rcases h ⟨m%15,by omega⟩ (by simp; omega) with hh|hh
  · exact ⟨32,hh⟩
  · exact ⟨33,hh⟩

theorem sitio (k M : Nat) (hm : M%3≠0) :
    ∃ t, 2<M+15*3^k*t ∧ Llega (M+15*3^k*t) := by
  obtain ⟨i,t,hi,he⟩ := levantar k M hm
  refine ⟨t,?_⟩
  rw [←he]
  constructor
  · have h : 16^1≤16^i := Nat.pow_le_pow_right (by decide) hi
    have := Nat.le_mul_of_pos_right (16^i) (show 0<M%15 by omega)
    omega
  rw [show 16^i=2^(4*i) by rw [Nat.pow_mul]]
  exact (avanza _ (4*i)).mp (by rw [dobles]; exact semillas M hm)

#print axioms sitio
end Altura
