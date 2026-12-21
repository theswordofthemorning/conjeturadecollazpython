import SufijoCritico

/- Mayorante positivo de la matriz de dos paridades. La matriz que
   se usa para sumar cuenta las dos ramas, sin el divisor 2. -/
namespace Visitas
open Salidas Reinicios Real TablaCritica
noncomputable section

def Regla.A (a : Regla) : ℝ := 2^a.t
def Regla.Z (a : Regla) : ℝ := 2^(a.t*a.s)
def Regla.H (a : Regla) : ℝ := 3^(a.t*a.c)

theorem Regla.AP (a : Regla) : 0 < a.A := by unfold Regla.A; positivity
theorem Regla.ZP (a : Regla) : 0 < a.Z := by unfold Regla.Z; positivity
theorem Regla.HP (a : Regla) : 0 < a.H := by unfold Regla.H; positivity
theorem Regla.base (a : Regla) : 0 < 2*a.H-a.Z := sub_pos.mpr a.valida.matriz.2.1

def vector (a : Regla) (i : ℕ) := if i=0 then 2*a.H-a.Z else a.Z
def matriz (a : Regla) (i j : ℕ) :=
  if i=0 then (if j=0 then a.Z / a.A else a.Z) else a.Z / a.H

theorem vector_pos (a : Regla) (i : ℕ) : 0 < vector a i := by
  unfold vector
  split
  · exact a.base
  · exact a.ZP

theorem matriz_pos (a : Regla) (i j : ℕ) : 0 < matriz a i j := by
  have p := a.AP
  have q := a.ZP
  have r := a.HP
  unfold matriz
  split_ifs <;> positivity

theorem domina (a : Regla) (i : ℕ) :
    matriz a i 0 * vector a 0 + matriz a i 1 * vector a 1 ≤ 2*vector a i := by
  have e : a.A*a.Z^2 ≤ (2*a.A-a.Z)*(2*a.H-a.Z) := a.valida.matriz.2.2
  have p := a.AP
  have r := a.HP
  by_cases u : i=0
  · simp only [vector,matriz,u,↓reduceIte,one_ne_zero]
    apply le_of_mul_le_mul_left _ p
    rw [mul_add,←mul_assoc,mul_div_cancel₀ _ p.ne']
    linarith only [e]
  · simp only [vector,matriz,u,↓reduceIte,one_ne_zero]
    apply le_of_mul_le_mul_left _ r
    rw [mul_add,←mul_assoc,mul_div_cancel₀ _ r.ne',←mul_assoc,mul_div_cancel₀ _ r.ne']
    exact le_of_eq (by ring)

def deuda (a : Regla) (q x : ℕ) :=
  a.t * (a.p * q - ((ceros q x:ℝ)-a.c*perdida q x))

def exposicion (a : Regla) (q h x : ℕ) : ℝ :=
  2^deuda a q x * sesgo h (iterar q x)

theorem exposicion_pos (a : Regla) (q h x : ℕ) : 0 < exposicion a q h x :=
  mul_pos (by positivity) (sesgo_pos _ _)

theorem sin_prefijo (a : Regla) (h x : ℕ) : exposicion a 0 h x = sesgo h x := by
  simp [exposicion,deuda,ceros,cero,iterar]

theorem sin_cola (a : Regla) (q x : ℕ) : exposicion a q 0 x = 2^deuda a q x := by
  simp [exposicion,sesgo,peso]

theorem factor_matriz (a : Regla) (x : ℕ) :
    (2:ℝ)^(a.t*(a.s-ccero x-a.c*lam*(x%2:ℕ))) = matriz a (x%2) (T x%2) := by
  have p : (0:ℝ)<2 := by norm_num
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · rcases Nat.mod_two_eq_zero_or_one (T x) with b|b
    · simp only [ccero,matriz,h,b,↓reduceIte,Nat.cast_one,Nat.cast_zero,mul_zero,
        sub_zero,and_self]
      rw [mul_sub,mul_one,rpow_sub p]
      rfl
    · simp [ccero,matriz,h,b,Regla.Z]
  · simp only [ccero,matriz,h,one_ne_zero,false_and,↓reduceIte,Nat.cast_zero,
      Nat.cast_one,sub_zero,mul_one]
    rw [mul_sub,rpow_sub p,show a.t*(a.c*lam)=lam*(a.t*a.c) by ring,
      rpow_mul p.le lam,dos_tres]
    rfl

theorem paso_exposicion (a : Regla) (q h x : ℕ) :
    exposicion a (q+1) h x = matriz a (x%2) (T x%2) * exposicion a q h (T x) := by
  have u : deuda a (q+1) x = a.t*(a.s-ccero x-a.c*lam*(x%2:ℕ)) + deuda a q (T x) := by
    rw [deuda,deuda,ceros,perdida_suma,Nat.cast_succ,Nat.cast_add,Regla.p]
    ring
  rw [exposicion,u,rpow_add (by norm_num : (0:ℝ)<2),factor_matriz,iterar,mul_assoc]
  rfl

theorem detecta {a : Regla} {m L q x : ℕ} (l : q≤L) (f : ¬Lee a m L q x) :
    (2:ℝ)^(d*m) < exposicion a q 0 x ∨
    (2:ℝ)^(d*m) < exposicion a q (L-q) x := by
  have v := a.positiva
  unfold Lee at f
  push Not at f
  by_cases b : a.p*q-d*m/a.t ≤ (ceros q x:ℝ)-a.c*perdida q x
  · obtain ⟨u,g⟩ := f b
    right
    obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Nat.add_sub_cancel_left,exposicion]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (compensa_pico u a) (by positivity))
    rw [←rpow_add (by norm_num : (0:ℝ)<2)]
    apply rpow_lt_rpow_of_exponent_lt (by norm_num)
    rw [Nat.cast_add] at g
    have c := (div_lt_iff₀ v).mp (lt_sub_comm.mp g)
    unfold deuda
    linarith only [c]
  · left
    rw [sin_cola]
    apply rpow_lt_rpow_of_exponent_lt (by norm_num)
    have c := (div_lt_iff₀ v).mp (lt_sub_comm.mp (lt_of_not_ge b))
    unfold deuda
    linarith only [c]

end
end Visitas

#print axioms Visitas.domina
#print axioms Visitas.paso_exposicion
#print axioms Visitas.detecta
