import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Suma en la fase aditiva c y el multiplicador z. En cada escala el
   pulso se anula por pares salvo coincidencia de los dos residuos. -/
namespace CancelacionPar
open Finset

def marca (g d x : ℕ) : ℤ := if x%g<d then 1 else 0
def pulso (g d x : ℕ) : ℤ := 2*marca (g*2) d x - marca g d x

theorem trasladar (n a : ℕ) (f : ℕ → ℤ) (p : ∀ i, f (i+n)=f i) :
    ∑ i ∈ range n, f (i+a) = ∑ i ∈ range n, f i := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h:=sum_range_succ (fun i => f (i+a)) n
    rw [sum_range_succ'] at h
    rw [Nat.add_comm n a,p,ih,Nat.zero_add] at h
    simp only [show ∀ i, i+(a+1)=i+1+a from fun i => by omega]
    exact add_right_cancel h

theorem digito (a u : ℕ) (h : 0<u) :
    a % (u*2) = a%u+u*(a/u%2) := by
  have p : a%u+u*(a/u%2)<u*2 := by
    have b:=Nat.mod_lt a h
    rcases Nat.mod_two_eq_zero_or_one (a/u) with c|c <;> rw [c] <;> simp <;> omega
  have r : a%u+u*(a/u%2)+(u*2)*(a/u/2)=a := by
    rw [Nat.add_assoc,Nat.mul_assoc u 2,←Nat.mul_add,Nat.mod_add_div,Nat.mod_add_div]
  calc
    _ = (a%u+u*(a/u%2)+(u*2)*(a/u/2))%(u*2) := by rw [r]
    _ = _ := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p]

theorem cambio {g d : ℕ} (p : 0<g) (b : d≤g) (x : ℕ) :
    pulso g d (x+g) = -pulso g d x := by
  unfold pulso marca
  rw [digito _ _ p,digito x _ p,Nat.add_mod_right,Nat.add_div_right _ p]
  rcases Nat.mod_two_eq_zero_or_one (x/g) with h|h
  · rw [show (x/g+1)%2=1 by omega,h]
    simp only [Nat.mul_one,Nat.mul_zero,Nat.add_zero,if_neg (show ¬x%g+g<d by omega)]
    omega
  · rw [show (x/g+1)%2=0 by omega,h]
    simp only [Nat.mul_one,Nat.mul_zero,Nat.add_zero,if_neg (show ¬x%g+g<d by omega)]
    omega

theorem mismo {g d x y : ℕ} (e : x%(g*2)=y%(g*2)) :
    pulso g d x=pulso g d y := by
  have a:=(Nat.mod_mod_of_dvd x (Nat.dvd_mul_right g 2)).symm
  rw [e,Nat.mod_mod_of_dvd y (Nat.dvd_mul_right g 2)] at a
  unfold pulso marca
  rw [a,e]

theorem periodo (g d x : ℕ) : pulso g d (x+g*2)=pulso g d x :=
  mismo (Nat.add_mod_right _ _)

theorem opuestos (n a b : ℕ) (h : a%2^(n+1)≠b%2^(n+1)) :
    ∃ w, (b*w)%2^(n+1)=(a*w+2^n)%2^(n+1) := by
  induction n with
  | zero => exact ⟨1,by simp at *; omega⟩
  | succ n ih =>
    by_cases r : a%2^(n+1)=b%2^(n+1)
    · let g:=2^(n+1)
      have p : 0<g:=by unfold g; positivity
      change a%(g*2)≠b%(g*2) at h
      change a%g=b%g at r
      rw [digito _ _ p,digito b _ p,r] at h
      have e : a/g%2≠b/g%2 := fun f => h (by rw [f])
      refine ⟨1,?_⟩
      simp only [Nat.mul_one, Nat.pow_succ 2 (n+1)]
      change b%(g*2)=(a+g)%(g*2)
      rw [digito _ _ p,digito (a+g) _ p,Nat.add_mod_right,
          Nat.add_div_right _ p,r,show (a/g+1)%2=b/g%2 by omega]
    obtain ⟨w,u⟩:=ih r
    refine ⟨2*w,?_⟩
    rw [Nat.mul_left_comm b,Nat.mul_left_comm a,show 2^(n+1+1)=2*2^(n+1) by ring,
        Nat.mul_mod_mul_left,u,←Nat.mul_mod_mul_left,
        Nat.mul_add 2 (a*w),show 2*2^n=2^(n+1) by ring]

def producto (g d a b z c : ℕ) : ℤ := pulso g d (c+a*z)*pulso g d (c+b*z)

theorem suma_opuesta {g d a b w : ℕ} (p : 0<g) (h : d≤g)
    (e : (b*w)%(g*2)=(a*w+g)%(g*2)) (z : ℕ) :
    ∑ c ∈ range (g*2), producto g d a b (z+w) c =
    -(∑ c ∈ range (g*2), producto g d a b z c) := by
  have i := trasladar (g*2) (a*w) (producto g d a b z) (by
    intro c
    unfold producto
    rw [Nat.add_right_comm c (g*2),periodo,Nat.add_right_comm c (g*2),periodo])
  rw [←i,←sum_neg_distrib]
  refine sum_congr rfl fun c _ => ?_
  have f : pulso g d (c+b*(z+w))=pulso g d (c+a*w+b*z+g) := by
    apply mismo
    rw [Nat.mul_add,←Nat.add_assoc,Nat.add_mod,e,
        ←Nat.add_mod,Nat.add_assoc c (a*w),Nat.add_comm (a*w) (b*z)]
    congr 1
    ring
  unfold producto
  rw [f,cambio p h,Nat.mul_add,←Nat.add_assoc,Nat.add_right_comm c (a*z),mul_neg]

theorem cruzada {g d a b M : ℕ} (p : 0<g) (h : d≤g) (v : g*2 ∣ M)
    (pot : ∃ n, g=2^n) (r : a%(g*2)≠b%(g*2)) :
    ∑ z ∈ range M, ∑ c ∈ range (g*2), producto g d a b z c = 0 := by
  obtain ⟨n,rfl⟩:=pot
  obtain ⟨w,e⟩:=opuestos n a b r
  have shift:=trasladar M w (fun z => ∑ c ∈ range (2^n*2), producto (2^n) d a b z c) (by
    intro i
    refine sum_congr rfl fun c _ => ?_
    have f : ∀ u, pulso (2^n) d (c+u*(i+M))=pulso (2^n) d (c+u*i) := by
      intro u
      apply mismo
      rw [Nat.mul_add,←Nat.add_assoc,Nat.add_mod,
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right v u),Nat.add_zero,Nat.mod_mod]
    unfold producto
    rw [f,f])
  have u : ∀ z, ∑ c ∈ range (2^n*2), producto (2^n) d a b (z+w) c =
      -(∑ c ∈ range (2^n*2), producto (2^n) d a b z c) := suma_opuesta p h e
  simp_rw [u] at shift
  rw [sum_neg_distrib] at shift
  omega

#print axioms cambio
#print axioms opuestos
#print axioms cruzada
end CancelacionPar
