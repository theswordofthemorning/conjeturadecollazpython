import CapasMoviles

/-! Precio inicial y densidad cero de la variación dentro de la lista.
  Para el primer tramo se deja una cota por el umbral m. -/
namespace CapasAltas
open Finset Filter Topology CollatzLocal CollatzLocal.Descent CollatzLocal.Narrow.TailDensity
open Auditoria Auditoria.Arbol Fuse Fuse.Linear TresPistas
open scoped Classical
noncomputable section
variable {m u h k n a b j D x : ℕ} {F : ℕ → Prop} {p q : Pt} {s : SetP} {δ : ℝ}
local notation "ℓ" => Ritmo.rango

def precio (m : ℕ) := (m:ℝ)+2*Listas.L

theorem precio_pos (m : ℕ) : 0<precio m := by
  unfold precio
  linarith only [Listas.Lgrande,Nat.cast_nonneg (α:=ℝ) m]

theorem corto (hk : 2≤k) : 2*Listas.tam k^4 ≤ k := by
  rcases Nat.eq_zero_or_pos (Listas.escala k) with e|e
  · simp only [Listas.tam,e,pow_zero,one_pow,mul_one,hk]
  refine le_trans ?_ (Listas.inferior k (by omega))
  rw [Listas.tam,←pow_mul,←pow_succ',Listas.lado]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem una (k : ℕ) :
    (Listas.tam k:ℝ)*Listas.mu 1 (paleta k) (Listas.tam k^4) ≤ 2*Listas.L := by
  have hn := tam_pos k
  have hs : Real.sqrt ((Listas.tam k^4:ℕ):ℝ)=(Listas.tam k:ℝ)^2 := by
    rw [Nat.cast_pow,show 4=2*2 by decide,pow_mul,Real.sqrt_sq (by positivity)]
  have hi : 1≤ancho k := by unfold ancho; omega
  have ht := Listas.superior_una hi (Listas.tam k^4)
  rw [hs,ancho,Nat.cast_mul,Nat.cast_ofNat] at ht
  apply le_of_mul_le_mul_left _ (show 0 < (Listas.tam k:ℝ) by positivity)
  unfold paleta ancho
  linarith only [ht]

theorem prefijo (hf : After m F) (hk : 2≤k) :
    (Listas.tam k:ℝ)*acum (luz (cambia F)) (2^(k+1)) ≤ precio m*2^(k+1) := by
  let j := Listas.tam k^4
  have hj : 2*j≤k := corto hk
  have hu : (Listas.tam k:ℝ)*2^j ≤ 2^(k+1) := by
    have hi : Listas.tam k ≤ j := Nat.le_self_pow (by decide) _
    have hh : Listas.tam k*2^j ≤ 2^(k+1) := by
      refine (Nat.mul_le_mul_right (2^j) (hi.trans (Nat.lt_two_pow_self.le))).trans ?_
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hh
  refine (mul_le_mul_of_nonneg_left (muchos hf (by omega : j ≤ k+1))
    (Nat.cast_nonneg (α:=ℝ) _)).trans ?_
  have h1 := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) m)
  have h2 := mul_le_mul_of_nonneg_left (una k) (show (0:ℝ)≤2^(k+1) by positivity)
  unfold precio j
  linarith only [h1,h2]

theorem acumulada (hf : After m F) (hu : 2≤ℓ u) :
    (Listas.tam (ℓ u):ℝ)*acum (luz (cambia F)) u ≤ 2*precio m*u := by
  have ha : 0<u := by by_contra! h; simp [show u=0 by omega,Ritmo.rango] at hu
  have hl : (2:ℝ)^ℓ u ≤ u := by exact_mod_cast Nat.pow_log_le_self 2 ha.ne'
  have hs : acum (luz (cambia F)) u ≤ acum (luz (cambia F)) (2^(ℓ u+1)) :=
    sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.lt_pow_succ_log_self (by decide : 1<2) u).le)
      (fun _ _ _ => by unfold luz;split <;> norm_num)
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0≤(Listas.tam (ℓ u):ℝ))).trans
    ((prefijo hf hu).trans ?_)
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left hl (precio_pos m).le]

theorem escasa (hf : After m F) : Sublinear (acum (luz (cambia F))) := by
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (2*precio m/ε)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (((crece_tam.comp RelojesLibres.crece).eventually
    (eventually_ge_atTop k)).and (RelojesLibres.crece.eventually (eventually_ge_atTop 2)))
  refine ⟨n,by positivity,fun u => ?_⟩
  have hu : 0≤acum (luz (cambia F)) u :=
    sum_nonneg (fun _ _ => by unfold luz;split <;> norm_num)
  rw [abs_of_nonneg hu]
  rcases lt_or_ge u n with h|h
  · have hh : acum (luz (cambia F)) u ≤ (u:ℝ) := by
      refine le_trans (sum_le_sum (s:=range u)
        (fun i _ => (show luz (cambia F) i ≤ 1 by unfold luz;split <;> norm_num))) ?_
      simp
    exact hh.trans ((Nat.cast_le.mpr h.le).trans (le_add_of_nonneg_left (by positivity)))
  obtain ⟨ha,hb⟩ := hn u h
  refine le_trans ?_ (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have h1 : 2*precio m < ε*Listas.tam (ℓ u) := by
    rw [mul_comm ε]
    exact (div_lt_iff₀ he).mp (hk.trans_le (Nat.cast_le.mpr ha))
  have h2 : (0:ℝ) < Listas.tam (ℓ u) := Nat.cast_pos.mpr (tam_pos _)
  apply le_of_mul_le_mul_left _ h2
  linarith only [acumulada hf hb,mul_le_mul_of_nonneg_right h1.le (Nat.cast_nonneg (α:=ℝ) u)]

end
#print axioms corto
#print axioms una
#print axioms prefijo
#print axioms acumulada
#print axioms escasa
end CapasAltas
