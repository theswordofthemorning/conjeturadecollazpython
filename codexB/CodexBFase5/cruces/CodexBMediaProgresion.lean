import CodexBPromedioSigno

/- Codex B · Las variaciones que desaparecen en media permiten cambiar
   de columna al promediar en cualquier progresión fija. -/
namespace CodexBMediaProgresion
open Auditoria.Arbol (acum)
open CodexBReparte Finset Filter Topology
open CodexBPromedioSigno (media)
noncomputable section
variable {f g h : ℕ → ℝ} {a b u r : ℕ} {p : ℝ}

def Proximas (f g : ℕ → ℝ) := Tendsto (fun n=>f n-g n) atTop (𝓝 0)
def variacion (f : ℕ → ℝ) (n : ℕ) := |f n-f (n+1)|
def Suave (f : ℕ → ℝ) := Tendsto (media (variacion f)) atTop (𝓝 0)

theorem Proximas.refl (f : ℕ → ℝ) : Proximas f f := by
  simp [Proximas]

theorem Proximas.sim (s : Proximas f g) : Proximas g f := by
  simpa only [neg_zero,neg_sub,Proximas] using (show Tendsto _ _ _ from s).neg

theorem Proximas.trans (s : Proximas f g) (t : Proximas g h) : Proximas f h := by
  unfold Proximas at *
  simpa only [sub_add_sub_cancel,add_zero] using s.add t

theorem Proximas.limite (s : Proximas f g) (t : Tendsto g atTop (𝓝 p)) :
    Tendsto f atTop (𝓝 p) := by
  unfold Proximas at s
  simpa only [sub_add_cancel,zero_add] using s.add t

theorem crece (k : 0<u) : Tendsto (fun n=>u*n) atTop atTop :=
  tendsto_atTop_mono (fun n=>Nat.le_mul_of_pos_left n k) tendsto_id

theorem Proximas.escala (s : Proximas f g) (k : 0<u) :
    Proximas (fun n=>f (u*n)) (fun n=>g (u*n)) := by
  unfold Proximas at *
  exact s.comp (crece k)

theorem restringe (l : ∀ i, 0≤f i) (s : Tendsto (media f) atTop (𝓝 0))
    (k : 0<u) (r : ℕ) :
    Tendsto (media (fun i=>f (u*i+r))) atTop (𝓝 0) := by
  have t := (s.comp (crece (show 0<u+r by omega))).const_mul ((u+r:ℕ):ℝ)
  rw [mul_zero] at t
  apply squeeze_zero _ _ t
  · exact fun i=>div_nonneg (sum_nonneg fun _ _=>l _) (by positivity)
  intro n
  have z : ((range n).image (fun i=>u*i+r)) ⊆ range ((u+r)*n) := by
    intro j p
    obtain ⟨i,e,rfl⟩ := mem_image.mp p
    have v := mem_range.mp e
    rw [mem_range,add_mul]
    exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left v k)
      (Nat.le_mul_of_pos_right _ (by omega))
  have q := sum_le_sum_of_subset_of_nonneg (f:=f) z (fun _ _ _=>l _)
  rw [sum_image (show Set.InjOn (fun i=>u*i+r) (range n : Set ℕ)
      from fun _ _ _ _ d=>Nat.mul_left_cancel k (Nat.add_right_cancel d))] at q
  simp only [Function.comp_apply,media,acum,Nat.cast_mul]
  refine (div_le_div_of_nonneg_right q (Nat.cast_nonneg n)).trans_eq ?_
  rw [←mul_div_assoc,mul_div_mul_left _ _ (by positivity)]

theorem vecinos (s : Suave f) (k : 0<u) (r : ℕ) :
    Proximas (media (fun i=>f (u*i+r))) (media (fun i=>f (u*i+r+1))) := by
  have t := restringe (fun i=>abs_nonneg (f i-f (i+1))) s k r
  unfold Proximas
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun _=>abs_nonneg _) _ t
  intro n
  simp only [media,acum,←sub_div,←sum_sub_distrib,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg n)

theorem corre (s : Suave f) (k : 0<u) (a b : ℕ) :
    Proximas (media (fun i=>f (u*i+a))) (media (fun i=>f (u*i+b))) := by
  have t (r : ℕ) : Proximas (media (fun i=>f (u*i+0))) (media (fun i=>f (u*i+r))) := by
    induction r with
    | zero => exact Proximas.refl _
    | succ r ih => exact ih.trans (by simpa only [Nat.add_succ] using vecinos s k r)
  exact (t a).sim.trans (t b)

theorem junta (s : Suave f) (k : 0<u) (r : ℕ) :
    Proximas (fun n=>media f (u*n)) (media (fun i=>f (u*i+r))) := by
  let g := fun i=>f (u*i+r)
  have t (b : ℕ) : Proximas (media (fun i=>f (b+u*i))) (media g) := by
    simpa only [add_comm b,g] using corre s k b r
  have l : Tendsto (fun n=>∑ b ∈ range u, (media (fun i=>f (b+u*i)) n-media g n))
      atTop (𝓝 (∑ _b ∈ range u, (0:ℝ))) :=
    tendsto_finsetSum _ (fun b _=>t b)
  have q := l.div_const (u:ℝ)
  simp only [sum_const_zero,zero_div] at q
  change Proximas _ (media g)
  unfold Proximas
  apply q.congr'
  filter_upwards [eventually_ge_atTop 1] with n v
  have a : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have b : (u:ℝ)≠0 := by exact_mod_cast k.ne'
  dsimp only [media,acum]
  rw [sum_sub_distrib,←Finset.sum_div,sum_const,card_range,nsmul_eq_mul,columnas u n f]
  push_cast
  field_simp

theorem progresion (s : Suave f) (t : Tendsto (media f) atTop (𝓝 p))
    (r u : ℕ) (k : 0<u) :
    Tendsto (media (fun i=>f (r+u*i))) atTop (𝓝 p) := by
  rw [show (fun i=>f (r+u*i))=(fun i=>f (u*i+r)) by funext i;rw [add_comm]]
  exact (junta s k r).sim.limite (t.comp (crece k))

end
end CodexBMediaProgresion
#print axioms CodexBMediaProgresion.restringe
#print axioms CodexBMediaProgresion.corre
#print axioms CodexBMediaProgresion.junta
#print axioms CodexBMediaProgresion.progresion
