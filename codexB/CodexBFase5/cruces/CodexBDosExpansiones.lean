import CodexBSumaInversa

/- Codex B · Las mismas preimágenes dan dos controles distintos.
   Uno cuenta por número de pasos. El otro compara tamaños con
   el exponente 3/4 y se comprueba elevando a la cuarta potencia. -/
namespace CodexBDosExpansiones
open CodexBTablaDeExpansion (pasos altura)
open CodexBExpansionLocal (toma otra lee reglas bueno sirve)
open CodexBSumaInversa (crece credito izq der)
attribute [local irreducible] pasos altura bueno
variable {x y z : ℕ} {a : ℝ}

noncomputable def A (x : ℕ) := (x:ℝ)^(3/4:ℝ)
noncomputable def F (x : ℕ) : ℝ := pasos (x%19683)
noncomputable def G (x : ℕ) : ℝ := (altura (x%19683):ℝ)/A x

theorem no_negativo (x : ℕ) : 0≤A x := by unfold A;positivity
theorem positivo (h : 0<x) : 0<A x := by unfold A;positivity
theorem mono (h : x≤y) : A x≤A y :=
  Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)
theorem cuarta (x : ℕ) : (A x)^4=(x:ℝ)^3 := by
  rw [A,←Real.rpow_mul_natCast (by positivity : 0≤(x:ℝ)),show
    (3/4:ℝ)*↑(4:ℕ)=↑(3:ℕ) by norm_num,Real.rpow_natCast]

theorem signos (x : ℕ) : 0≤F x ∧ 0≤G x :=
  ⟨Nat.cast_nonneg _,div_nonneg (Nat.cast_nonneg _) (no_negativo _)⟩

theorem banda (l : x%3≠0) :
    250≤F x ∧ F x≤1000 ∧ 1250/A x ≤ G x ∧ G x ≤ 50000/A x := by
  obtain ⟨b,c,d,e,_⟩ := reglas l
  unfold F G
  exact ⟨by exact_mod_cast b,by exact_mod_cast c,
    div_le_div_of_nonneg_right (by exact_mod_cast d) (no_negativo _),
    div_le_div_of_nonneg_right (by exact_mod_cast e) (no_negativo _)⟩

theorem valor (y : ℕ) : (toma pasos y:ℝ)=credito F y := by
  rw [lee,credito];split <;> simp [F]

theorem pasos_crecen : crece F (13/10) := by
  intro z l
  have h : 13*F z ≤ 10*((toma pasos (2*z):ℝ)+↑(otra pasos z)) := by
    unfold F
    exact_mod_cast (reglas l).2.2.2.2.1
  rw [otra,valor] at h
  unfold izq der
  split
  · rename_i p
    rw [ite_eq_left p,valor] at h
    linarith only [h]
  rename_i p
  rw [ite_eq_right p,Nat.cast_zero] at h
  linarith only [h]

theorem peso_izq (x : ℕ) : 594*A (izq x) ≤ 1000*A x := by
  apply (pow_le_pow_iff_left₀ (mul_nonneg (by norm_num) (no_negativo _))
    (mul_nonneg (by norm_num) (no_negativo _)) (by decide : 4≠0)).mp
  rw [mul_pow,mul_pow,cuarta,cuarta,izq]
  push_cast
  linarith only [show 0≤(x:ℝ)^3 by positivity]

theorem peso_der (x : ℕ) : 1355*A (der x) ≤ 1000*A x := by
  apply (pow_le_pow_iff_left₀ (mul_nonneg (by norm_num) (no_negativo _))
    (mul_nonneg (by norm_num) (no_negativo _)) (by decide : 4≠0)).mp
  have h : 3*(der x:ℝ)≤2*(x:ℝ) := by
    exact_mod_cast (show 3*der x≤2*x by unfold der;omega)
  have g := pow_le_pow_left₀ (by positivity) h 3
  rw [mul_pow,mul_pow,cuarta,cuarta]
  linarith only [g,show 0≤(x:ℝ)^3 by positivity]

theorem multiplica (l : 0<x) (b : a*A y≤1000*A x) :
    a*(toma altura y:ℝ)/A x ≤ 1000*credito G y := by
  rw [lee,credito]
  by_cases h : bueno y
  · rw [ite_eq_left h,ite_eq_left h,G,←mul_div_assoc]
    have v : 0<y := by have := (sirve h).1;omega
    rw [div_le_div_iff₀ (positivo l) (positivo v),mul_right_comm,mul_right_comm (1000:ℝ)]
    exact mul_le_mul_of_nonneg_right b (Nat.cast_nonneg _)
  rw [ite_eq_right h,ite_eq_right h,Nat.cast_zero,mul_zero,zero_div,mul_zero]

theorem altura_crece : crece G (1005/1000) := by
  intro x l
  have t : 0<x := by omega
  have d := multiplica t (peso_izq x)
  have e : 1355*(otra altura x:ℝ)/A x ≤
      1000*(if x%3=2 then credito G (der x) else 0) := by
    rw [otra]
    split
    · exact multiplica t (peso_der x)
    simp
  have v : (1005:ℝ)*↑(altura (x%19683)) ≤
      594*↑(toma altura (izq x))+1355*↑(otra altura x) := by
    unfold izq
    exact_mod_cast (reglas l).2.2.2.2.2
  have f := div_le_div_of_nonneg_right v (no_negativo x)
  rw [add_div,mul_div_assoc] at f
  change 1005*G x ≤ _ at f
  linarith only [d,e,f]

end CodexBDosExpansiones
#print axioms CodexBDosExpansiones.cuarta
#print axioms CodexBDosExpansiones.banda
#print axioms CodexBDosExpansiones.pasos_crecen
#print axioms CodexBDosExpansiones.altura_crece
