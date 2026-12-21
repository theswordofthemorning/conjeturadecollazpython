import Preparar

/-!
  La pendiente es la que fija la escala. Un mismo d sirve en toda
  la progresión, aun cuando el primer término útil sea posterior.
-/
namespace TrasCorte
open Salidas SegundaVuelta

variable {a b h s z n y t u e p d x : ℕ}

theorem escala (ho : a%2=1) (hb : 0<b) (h0 : 2^h*b<a) :
    ∃ d : ℕ, 2^(h+d)*b<a ∧ a<2^(h+d+1)*b := by
  have existe : ∃ i, a<2^(h+i+1)*b := by
    refine ⟨a,?_⟩
    have x : a<2^a := Nat.lt_two_pow_self
    have v : 2^a≤2^(h+a+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have w := Nat.mul_le_mul_left (2^(h+a+1)) (show 1≤b from hb)
    rw [mul_one] at w
    omega
  obtain ⟨i,hi⟩ := existe
  induction i with
  | zero => exact ⟨0,h0,hi⟩
  | succ i ih =>
    by_cases c : 2^(h+i+1)*b<a
    · exact ⟨i+1,c,hi⟩
    apply ih
    rw [pow_succ',mul_assoc] at c ⊢
    omega

theorem ajuste (hz : z=0 ∨ z=1) (hs : s=0 ∨ s=1)
    (ho : a%2=1) (hb : 0<b) (h : 3*b≤3^s*a) :
    ∃ d : ℕ, 2^(previo z+d)*b < A z s*a ∧ A z s*a < 2^(previo z+d+1)*b := by
  apply escala _ hb
  · rcases hz with rfl|rfl <;> rcases hs with rfl|rfl <;>
      norm_num [A,previo] at h ⊢ <;> omega
  · unfold A
    rw [Nat.mul_mod,ho]
    norm_num [Nat.mul_mod,Nat.pow_mod]

theorem ampliar (h : b<a) (ht : n≤t) : n+b*t ≤ y+a*t := by
  have f := Nat.mul_le_mul_right t h
  rw [Nat.succ_mul] at f
  omega

def base (A C y n e : ℕ) := n+2^e*n+(A*y+C)+1

theorem franja {A C : ℕ} (h : b<a)
    (h1 : 2^e*b<A*a) (h2 : A*a<2^(e+1)*b)
    (ht : base A C y n e≤t) (he : A*(y+a*t)+C=2^e*x) :
    n+b*t ≤ y+a*t ∧ n+b*t≤x ∧ x<2*(n+b*t) := by
  unfold base at ht
  have g : 2^e*x=A*y+C+A*a*t := by rw [←he];ring
  refine ⟨ampliar h (by omega),?_,?_⟩
  · refine Nat.le_of_mul_le_mul_left ?_ (show 0<2^e by positivity)
    rw [mul_add,←mul_assoc (2^e) b]
    exact (ampliar h1 (y:=A*y+C) (n:=2^e*n) (by omega)).trans_eq g.symm
  · apply Nat.lt_of_mul_lt_mul_left (a:=2^e)
    rw [g,←mul_assoc,←pow_succ,mul_add,←mul_assoc (2^(e+1)) b]
    have f := Nat.mul_le_mul_right t h2
    rw [Nat.succ_mul] at f
    omega

theorem fijar {A C : ℕ} (ho : (A*a)%2=1) (e p y B : ℕ) :
    ∃ i₀ : ℕ, ∀ i : ℕ,
    let t := i₀+2^(e+p+2)*i
    B≤t ∧ ∃ x q, A*(y+a*t)+C=2^e*x ∧ x+1=2^p*q ∧ 3^p*q%4=1 := by
  obtain ⟨k,r,hk,h⟩ := seleccionar (A*a) (A*y+C+2^e) (2^e*(2^p*3^p)) (e+p+2) ho
  refine ⟨k+2^(e+p+2)*B,?_⟩
  intro i
  let t := k+2^(e+p+2)*B+2^(e+p+2)*i
  have hb : B≤2^(e+p+2)*B := by
    have f := Nat.mul_le_mul_right B (show 1≤2^(e+p+2) by exact Nat.pow_pos (by decide))
    simpa only [one_mul] using f
  let q := 3^p+4*(r+A*a*(B+i))
  let x := 2^p*q-1
  have hx : x+1=2^p*q := Nat.sub_add_cancel (show 0<2^p*q by unfold q; positivity)
  refine ⟨by omega,x,q,?_,hx,?_⟩
  · apply Nat.add_right_cancel (m:=2^e)
    change A*(y+a*t)+C+2^e=2^e*x+2^e
    calc
      _ = A*y+C+2^e+A*a*k+A*a*(2^(e+p+2)*(B+i)) := by unfold t;ring
      _ = 2^e*(2^p*q) := by rw [h,pow_add (2:ℕ) (e+p),pow_add (2:ℕ) e];unfold q;ring
      _ = _ := by rw [←hx,mul_add,mul_one]
  · unfold q
    rw [mul_add,mul_left_comm (3^p) 4,Nat.add_mul_mod_self_left,←mul_pow]
    norm_num [Nat.pow_mod]

#print axioms ajuste
#print axioms franja
#print axioms fijar
end TrasCorte
