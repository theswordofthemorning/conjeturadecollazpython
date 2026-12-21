import Precision
import Precio

namespace IgualPeso
open Salidas Reinicios Precision
variable {j r s u v x y : ℕ}

def coincide (j x y : ℕ) :=
  peso j x = peso j y ∧ iterar j x = iterar j y

theorem misma_fila (a : r<2^j) (b : s<2^j) :
    coincide j (r+2^j*u) (s+2^j*v) ↔ coincide j r s ∧ u=v := by
  rw [coincide,coincide,(alzar j r u).1,(alzar j s v).1,(alzar j r u).2,(alzar j s v).2]
  constructor
  · rintro ⟨h,e⟩
    have g := porDebajo j r 1 (by simpa)
    have k := porDebajo j s 1 (by simpa)
    rw [mul_one,h] at g
    rw [mul_one] at k
    rw [h] at e
    have eq := congrArg (fun t => t % 3^peso j s) e
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt g,Nat.mod_eq_of_lt k] at eq
    rw [eq] at e
    exact ⟨⟨h,eq⟩,Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel e)⟩
  · rintro ⟨⟨h,e⟩,rfl⟩
    exact ⟨h,by rw [h,e]⟩

theorem peso_le (j x : ℕ) : peso j x ≤ j := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => rw [peso]; have := ih (T x); omega

theorem maximo (j x : ℕ) :
    2^j*2^peso j x*(iterar j x+1) ≤ 3^peso j x*(2^peso j x*x+2^j) := by
  induction j generalizing x with
  | zero => simp [peso,iterar]
  | succ j ih =>
    have h := ih (T x)
    have f : 2^peso j (T x) ≤ 2^j := Nat.pow_le_pow_right (by decide) (peso_le _ _)
    rw [peso,iterar]
    rcases Nat.mod_two_eq_zero_or_one x with a|a
    · have d : x=2*T x := by rw [T,ite_eq_left a]; omega
      rw [a,zero_add,pow_succ' 2 j]
      calc
        _ = 2*(2^j*2^peso j (T x)*(iterar j (T x)+1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left 2 h
        _ = _ := by rw [mul_comm 2, mul_assoc]; congr 1; nlinarith [congrArg (fun t => 2^peso j (T x)*t) d]
    · have d : 3*x+1=2*T x := by rw [T,ite_eq_right (by omega)]; omega
      rw [a,add_comm 1,pow_succ' 2 j,pow_succ' 2 (peso _ _),pow_succ' 3 (peso _ _)]
      calc
        _ = 4*(2^j*2^peso j (T x)*(iterar j (T x)+1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left 4 h
        _ = 3^peso j (T x)*(2*2^peso j (T x)*(3*x+1)+4*2^j) := by rw [d]; ring
        _ ≤ 3^peso j (T x)*(3*((2*2^peso j (T x))*x+2*2^j)) := by
          apply Nat.mul_le_mul_left
          nlinarith
        _ = _ := by ring

theorem distancia (h : coincide j x y) : x < y+2^(j-peso j x) := by
  obtain ⟨w,e⟩ := h
  have g := maximo j y
  have k := Nat.mul_le_mul_right (2^peso j x) (Precio.inferior j x)
  rw [w,e] at k
  have a : 2^peso j y*2^(j-peso j y)=2^j := by rw [←pow_add,Nat.add_sub_of_le (peso_le ..)]
  rw [w]
  apply Nat.lt_of_mul_lt_mul_left (a:=3^peso j y*2^peso j y)
  calc
    _ = 3^peso j y*x*2^peso j y := by ring
    _ ≤ _ := k
    _ < 2^j*2^peso j y*(iterar j y+1) := by
      rw [mul_assoc,mul_comm (iterar j y),←mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by positivity)
    _ ≤ _ := g
    _ = _ := by rw [mul_assoc (3^_),mul_add (2^_),a]

theorem menor (a : r<2^j) (u : ℕ) :
    (∃ y, 0<y ∧ y<r+2^j*u ∧ coincide j (r+2^j*u) y) ↔
    (∃ s, 0<s ∧ s<r ∧ coincide j r s) := by
  constructor
  · rintro ⟨y,hy,b,h⟩
    have d := Nat.mod_add_div y (2^j)
    have k := (misma_fila (u:=u) (v:=y/2^j) a (Nat.mod_lt y (by positivity))).mp (by rw [d];exact h)
    rw [k.2] at b
    have e : y%2^j<r := by omega
    refine ⟨y%2^j,?_,e,k.1⟩
    have t := k.1.2
    by_contra! hn
    rw [show y%2^j=0 by omega,Precision.cero] at t
    have z := Precio.inferior j r
    rw [t,mul_zero] at z
    exact (not_lt_of_ge z) (Nat.mul_pos (by positivity) (by omega))
  · rintro ⟨s,hs,b,h⟩
    exact ⟨s+2^j*u,by omega,by omega,(misma_fila a (b.trans a)).mpr ⟨h,rfl⟩⟩

end IgualPeso

#print axioms IgualPeso.menor

#print axioms IgualPeso.misma_fila
#print axioms IgualPeso.maximo
#print axioms IgualPeso.distancia
