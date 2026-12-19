import MargenLibre

/-!
  Dos formas afines con el mismo parámetro. Si hay una reunión alta, una
  separación diofántica elemental fuerza la igualdad de coeficientes.
-/
namespace RelojesLibres
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power
open scoped Classical
variable {a b c d x y u i j : ℕ} {M z P Q : ℝ}

def Iguales (a x i c y j : ℕ) :=
  a*3^oddCount x i*2^j = c*3^oddCount y j*2^i

theorem ordenado (ha : Preciso M z (gain x i*((a:ℝ)*u)))
    (hc : Preciso M z (gain y j*((c:ℝ)*u)))
    (hm : 1≤M) (hj : (c:ℝ)*2^(i-j) ≤ M)
    (hw : oddCount y j ≤ oddCount x i) : Iguales a x i c y j := by
  let m := c*2^(i-j)
  let n := a*2^(j-i)*3^(oddCount x i-oddCount y j)
  have he : (m:ℝ)*(gain x i*((a:ℝ)*u))=(n:ℝ)*(gain y j*((c:ℝ)*u)) := by
    have h1 : (3:ℝ)^(oddCount x i-oddCount y j)*3^oddCount y j = 3^oddCount x i :=
      by rw [←pow_add,Nat.sub_add_cancel hw]
    have h2 : (2:ℝ)^(i-j)*2^j=2^(j-i)*2^i := by rw [←pow_add,←pow_add]; congr 1; omega
    unfold m n gain
    push_cast
    field_simp
    linear_combination (a:ℝ)*c*u*3^oddCount x i*h2 - (a:ℝ)*c*u*2^(j-i)*2^i*h1
  have hk : m=n := una_fraccion ha hc hm (by simpa only [m,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat] using hj) he
  have h1 : 3^(oddCount x i-oddCount y j)*3^oddCount y j = 3^oddCount x i :=
    by rw [←pow_add,Nat.sub_add_cancel hw]
  have h2 : 2^(i-j)*2^j=2^(j-i)*2^i := by rw [←pow_add,←pow_add]; congr 1; omega
  unfold Iguales
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^(i-j))
  calc
    _ = n*3^oddCount y j *2^i := by
      unfold n
      rw [←h1,←mul_assoc,mul_assoc _ (2^j),mul_comm (2^j),h2]
      ring
    _ = _ := by rw [←hk]; unfold m; ring

theorem iguales (hx : x=a*u+b) (hy : y=c*u+d) (hp : 0<x) (hq : 0<y)
    (hm : 1≤M) (hi : (a:ℝ)*2^(j-i) ≤ M) (hj : (c:ℝ)*2^(i-j) ≤ M)
    (hf : ∀ t ≤ i, 2*M*((i:ℝ)+1+b)+1 ≤ advance x t)
    (hg : ∀ t ≤ j, 2*M*((j:ℝ)+1+d)+1 ≤ advance y t)
    (he : advance x i=advance y j) : Iguales a x i c y j := by
  have ha := preciso hx hp hm rfl hf
  have hc := preciso hy hq hm (congrArg Nat.cast he.symm) hg
  rcases le_total (oddCount y j) (oddCount x i) with hw|hw
  · exact ordenado ha hc hm hj hw
  · exact Eq.symm (ordenado hc ha hm hi hw)

theorem mismo_tiempo {r s : ℕ} (h : 3^r*2^j = 3^s*2^i) : i=j ∧ r=s := by
  have uno {a b c d : ℕ} (he : 3^c*2^b = 3^d*2^a) : a ≤ b := by
    by_contra! hl
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hl)
    rw [hk,Nat.succ_eq_add_one,Nat.add_assoc,pow_add,←mul_assoc,
      mul_comm (3^d) (2^b),mul_comm (3^c),mul_assoc] at he
    have ho : 3^c = 3^d*2^(1+k) := Nat.eq_of_mul_eq_mul_left (by positivity) he
    rw [pow_add,pow_one] at ho
    have hv : Odd (3^c) := (by decide : Odd 3).pow
    rw [ho] at hv
    have he := Nat.odd_iff.mp hv
    rw [mul_left_comm, Nat.mul_mod_right] at he
    contradiction
  have ht : i=j := le_antisymm (uno h) (uno h.symm)
  rw [ht] at h
  exact ⟨ht,(Nat.pow_right_injective (by decide : 1<3)) (Nat.eq_of_mul_eq_mul_right
    (by positivity) h)⟩

theorem sincronas {r s : ℕ} (he : Iguales (3^r) x i (3^s) y j) :
    i=j ∧ r+oddCount x i=s+oddCount y j := by
  unfold Iguales at he
  rw [←pow_add,←pow_add] at he
  exact mismo_tiempo he

#print axioms ordenado
#print axioms iguales
#print axioms mismo_tiempo
#print axioms sincronas
end RelojesLibres
