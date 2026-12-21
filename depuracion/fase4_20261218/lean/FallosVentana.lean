import MediaMatriz

/- Una suma no negativa cubre simultáneamente todos los prefijos
   y todos los máximos que podrían servir de corte. -/
namespace Visitas
open Salidas Reinicios Finset TablaCritica
noncomputable section
open scoped Classical
variable {m L x n : ℕ}

def precio (L y : ℕ) : ℝ :=
  ∑ a∈reglas, ∑ q∈range (L+1), (exposicion a q 0 y + exposicion a q (L-q) y)

def constante : ℝ := ∑ a∈reglas, (coef a + coef a)

theorem precio_nn (L y : ℕ) : 0≤precio L y := by
  apply sum_nonneg
  intro a _
  exact sum_nonneg (fun _ _ => (add_pos (exposicion_pos _ _ _ _) (exposicion_pos _ _ _ _)).le)

theorem constante_nn : 0≤constante :=
  sum_nonneg (fun _ _ => (add_pos (coef_pos _) (coef_pos _)).le)

theorem caro (f : ¬ Ventana m L x) : (2:ℝ)^(d*m) ≤ precio L x := by
  unfold Ventana at f
  push Not at f
  obtain ⟨a,p,q,l,u⟩ := f
  have e (b : Regla) (i : ℕ) : 0 ≤ exposicion b i 0 x + exposicion b i (L-i) x :=
    (add_pos (exposicion_pos _ _ _ _) (exposicion_pos _ _ _ _)).le
  unfold precio
  apply le_trans _ (single_le_sum (fun b _ => sum_nonneg (fun i _ => e b i)) p)
  apply le_trans _ (single_le_sum (fun i _ => e a i) (mem_range.mpr (Nat.lt_succ_of_le l)))
  rcases detecta l u with z|z
  · exact z.le.trans (le_add_of_nonneg_right (exposicion_pos _ _ _ _).le)
  · exact z.le.trans (le_add_of_nonneg_left (exposicion_pos _ _ _ _).le)

theorem normal (L y : ℕ) :
    (∑ i∈range (2^L), precio L (y+i)) ≤ constante * (L+1:ℝ)*2^L := by
  unfold precio constante
  rw [sum_comm,sum_mul,sum_mul]
  apply sum_le_sum
  intro a _
  rw [sum_comm]
  have e : (coef a + coef a) * (L+1:ℝ) * 2^L =
      ∑ _q∈range (L+1), (coef a * (2:ℝ)^L+coef a * 2^L) := by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  rw [e]
  apply sum_le_sum
  intro q h
  rw [sum_add_distrib]
  have l := mem_range.mp h
  exact add_le_add (media_intervalo a y (by omega)) (media_intervalo a y (by omega))

theorem extiende (n L y : ℕ) :
    (∑ i∈range (n*2^L), precio L (y+i)) ≤ n * (constante * (L+1:ℝ)*2^L) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,Nat.cast_succ,add_mul,one_mul]
    apply add_le_add ih
    simpa only [Nat.add_assoc] using normal L (y+n*2^L)

theorem ventana_mala (s : Finset ℕ) (h : ∀ y∈s, ¬ Ventana m L y)
    (u : ∀ y∈s, ∀ z∈s, y<z+n*2^L) :
    (#s:ℝ)*(2:ℝ)^(d*m) ≤ n * (constante * (L+1:ℝ)*2^L) := by
  rcases s.eq_empty_or_nonempty with e|e
  · have z := constante_nn
    rw [e,card_empty,Nat.cast_zero,zero_mul]
    positivity
  let a := s.min' e
  have l (i : ℕ) (hi : i∈s) : a ≤ i := min'_le s i hi
  have b (i : ℕ) (hi : i∈s) : a+(i-a)=i := Nat.add_sub_of_le (l _ hi)
  apply le_trans _ (extiende n L a)
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum_of_injOn (fun i => i-a)
  · intro i hi j hj c
    exact (b i hi).symm.trans ((congrArg (a+·) c).trans (b j hj))
  · intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    apply mem_range.mpr
    have g : k<a+n*2^L := u k hk a (min'_mem _ e)
    have j := l _ hk
    omega
  · intro i hi
    rw [b _ hi]
    exact caro (h _ hi)
  · exact fun _ _ _ => precio_nn _ _

end
end Visitas

#print axioms Visitas.caro
#print axioms Visitas.normal
#print axioms Visitas.ventana_mala
