import ParLargo

/-! La longitud de referencia se ajusta al nivel p.1, incluso cuando
  todos los pasos del prefijo condicionado fueron impares. -/
namespace Longitud
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open Salidas Reinicios
open scoped Classical
noncomputable section
variable {p q : Pt} {x P : ℝ} {n j a b w r k N m t : ℕ}

theorem dispersion (A : Prefijos.Arbol) (h : A.peso 0 0=0) (j : ℕ) :
    (∑ r ∈ range (2^j), (2*(A.peso j r:ℝ)-j)^2)=(2:ℝ)^j*j := by
  induction j with
  | zero => simp [h]
  | succ j ih =>
    have e := Prefijos.ramas A (fun _ => 0) j (fun b => (2*(b:ℝ)-(↑(j+1:ℕ)))^2)
    have hV (i : ℕ) : Prefijos.vivos A (fun _ => 0) i = range (2^i) := by
      ext t; simp [Prefijos.vivos,Prefijos.Pasa]
    simp only [hV,Nat.zero_le,ite_true] at e
    rw [e]
    have t (r : ℕ) : (2*(A.peso j r:ℝ)-↑(j+1:ℕ))^2 +
        (2*(↑(A.peso j r+1:ℕ):ℝ)-↑(j+1:ℕ))^2 =
        2*(2*(A.peso j r:ℝ)-j)^2 + 2 := by push_cast; ring
    rw [sum_congr rfl (fun r _ => t r),sum_add_distrib,←mul_sum,ih,
      sum_const,card_range,nsmul_eq_mul,pow_succ (2:ℝ) j]
    push_cast
    ring

theorem segundo (w j : ℕ) :
    (∑ r ∈ range (2^j*w), (2*(peso j r:ℝ)-j)^2)=(2:ℝ)^j*w*j := by
  have h := dispersion Tramos.binario (by rfl) j
  simp only [Tramos.binario,RelojesLibres.impares] at h
  have ht (i r : ℕ) : (2*(peso j (2^j*i+r):ℝ)-j)^2 = (2*(peso j r:ℝ)-j)^2 := by
    rw [Nat.add_comm _ r,(alzar _ _ _).2]
  rw [acumular _ _ _ ht,h]
  ring

def largo (p : Pt) := 2*p.1
def cantidad (p : Pt) (w : ℕ) := 2^largo p*w
def base (j r : ℕ) : Pt := (peso j r,iterar j r)

theorem cuadrado (p q : Pt) :
    4*(gap p q:ℝ)^2 = (2*(q.1:ℝ)-largo p)^2 := by
  unfold gap largo Nat.dist
  rcases le_total p.1 q.1 with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]
    push_cast; ring
  rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]
  push_cast; ring

theorem equilibra (w : ℕ) (p : Pt) :
    4*(∑ r ∈ range (cantidad p w), (gap p (base (largo p) r):ℝ)^2) =
    (cantidad p w:ℝ)*largo p := by
  rw [mul_sum,sum_congr rfl (fun i _ => cuadrado p (base (largo p) i))]
  unfold cantidad
  push_cast
  exact segundo w _

end
#print axioms dispersion
#print axioms segundo
#print axioms cuadrado
#print axioms equilibra
end Longitud
