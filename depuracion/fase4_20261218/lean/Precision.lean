import EntreMapas

/-!
  Información ternaria que conserva un prefijo físico de T.
  La unidad de una consulta es la palabra de un visitante.
-/
namespace Precision
open Salidas Reinicios

variable {d a l h j W x y n m : ℕ}

theorem crecer (d h x b : ℕ) :
    iterar h (x+2^h*(3^d*b)) = iterar h x + 3^(d+peso h x)*b ∧
    peso h (x+2^h*(3^d*b)) = peso h x := by
  obtain ⟨e,f⟩ := alzar h x (3^d*b)
  exact ⟨by rw [e,pow_add]; ring,f⟩

theorem porDebajo (l x q : ℕ) (hx : x<2^l*q) :
    iterar l x < 3^peso l x*q := by
  induction l generalizing x q with
  | zero => simpa [iterar,peso] using hx
  | succ l ih =>
    rw [iterar,peso,pow_add,mul_comm (3^(x%2)),mul_assoc]
    apply ih
    rw [pow_succ',mul_assoc] at hx
    rcases Nat.mod_two_eq_zero_or_one x with hx'|hx'
    · rw [hx',pow_zero,one_mul]
      unfold T
      rw [ite_eq_left hx']
      omega
    · rw [hx',pow_one,←mul_assoc,mul_comm (2^l),mul_assoc]
      unfold T
      rw [ite_eq_right (by omega)]
      omega

theorem cero (l : ℕ) : iterar l 0=0 := by
  induction l with
  | zero => rfl
  | succ l ih => exact ih

/-- Una congruencia de llegada a un sitio positivo basta para un visitante real. -/
theorem visitante (hy : 0<y) (hp : peso l m=a)
    (he : iterar l m % 3^a=y%3^a) :
    ∃ u : ℕ, 0<u ∧ peso l u=a ∧ iterar l u=y := by
  let r := m%2^l
  have er : r+2^l*(m/2^l)=m := Nat.mod_add_div _ _
  obtain ⟨e,f⟩ := alzar l r (m/2^l)
  rw [er] at e f
  have g : peso l r=a := f.symm.trans hp
  have u := porDebajo l r 1 (by rw [mul_one]; exact Nat.mod_lt _ (by positivity))
  rw [g,mul_one] at u
  rw [e,g,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt u] at he
  obtain ⟨p,q⟩ := alzar l r (y/3^a)
  rw [g,he,Nat.mod_add_div] at p
  refine ⟨_,?_,q.trans g,p⟩
  by_contra bad
  have : r+2^l*(y/3^a)=0 := by omega
  rw [this,cero] at p
  omega

/-- Comparación estricta de pendientes en el centro o en un lado. -/
def Marca (d x W j : ℕ) : Prop :=
  ∃ l m, peso l m≤d ∧ iterar l m % 3^peso l m=x%3^peso l m ∧
    3^W*2^l < 3^peso l m*2^j

theorem aumenta (h : d≤a) (c : Marca d x W j) : Marca a x W j := by
  obtain ⟨i,u,b,e,p⟩ := c
  exact ⟨i,u,le_trans b h,e,p⟩

theorem conserva (d x W j t : ℕ) :
    Marca d (x+3^d*t) W j ↔ Marca d x W j := by
  have modular (a : ℕ) (h : a≤d) : (x+3^d*t)%3^a=x%3^a := by
    rw [← Nat.add_sub_of_le h,pow_add,mul_assoc,Nat.add_mul_mod_self_left]
  constructor
  · rintro ⟨l,m,h,e,p⟩
    exact ⟨l,m,h,e.trans (modular _ h),p⟩
  · rintro ⟨l,m,h,e,p⟩
    exact ⟨l,m,h,e.trans (modular _ h).symm,p⟩

theorem lados (d x t : ℕ) :
    let y := x+3^(d+1)*t
    y/3=x/3+3^d*t ∧ 3*y+y%3=3*x+x%3+3^(d+2)*t := by
  dsimp
  rw [pow_succ' _ d,pow_succ' _ (d+1),pow_succ' _ d,mul_assoc 3 (3^d) t]
  constructor
  · omega
  · have e : (x+3*(3^d*t))%3=x%3 := by omega
    rw [e]
    ring

/-- Limita el largo del visitante, sin enumerar palabras. -/
theorem largo (ha : 13+a≤W) (g : 3^W*2^l<3^a*2^j) : l+21≤j := by
  by_contra bad
  have e : 2^j ≤ 2^(l+20) := Nat.pow_le_pow_right (by decide) (by omega)
  have f : 3^(13+a) ≤ 3^W := Nat.pow_le_pow_right (by decide) ha
  apply Nat.not_le_of_lt g
  calc
    _ ≤ 3^a*2^(l+20) := Nat.mul_le_mul_left _ e
    _ = 3^a*(2:ℕ)^20*2^l := by rw [pow_add]; ring
    _ ≤ 3^a*3^13*2^l := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide))
    _ = 3^(13+a)*2^l := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ f

theorem hasta46 (hj : j≤46) (hd : 13+d≤W) (hx : 0<x) (h : Marca d x W j) :
    ∃ l m, l≤25 ∧ 0<m ∧ iterar l m=x ∧ peso l m≤d ∧ 3^W*2^l<3^peso l m*2^j := by
  obtain ⟨l,m,hm,he,hp⟩ := h
  obtain ⟨u,hu,g,t⟩ := visitante hx rfl he
  have := largo (by omega) hp
  exact ⟨l,u,by omega,hu,t,g.trans_le hm,by rw [g]; exact hp⟩

end Precision

#print axioms Precision.crecer
#print axioms Precision.visitante
#print axioms Precision.aumenta
#print axioms Precision.conserva
#print axioms Precision.lados
#print axioms Precision.hasta46
