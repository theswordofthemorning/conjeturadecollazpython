import CodexBReglaV

/- Codex B · Cualquier lista apta tiene pocas entradas en cada
   franja de tamaño 32^n. El coste máximo de las franjas aún no
   abiertas tiene una cota geométrica explícita. -/
namespace CodexBColaV
open Salidas Finset CodexBReglaV Filter Topology
variable {s t : Finset ℕ} {n m : ℕ} {R : ℕ → Finset ℕ → Prop} {w : ℕ → ℝ}

structure Carga (w : ℕ → ℝ) : Prop where
  no_neg : ∀ x, 0<x → 0≤w x
  cota : ∀ x, 0<x → w x≤1/x

noncomputable def resto (n : ℕ) := (1856/3:ℝ)*(29/32:ℝ)^n

theorem positivo (n : ℕ) : 0<resto n := by unfold resto;positivity

theorem agota : Tendsto resto atTop (𝓝 0) := by
  unfold resto
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤29/32) (by norm_num)).const_mul (1856/3)

theorem cantidad (r : Regla R) (p : Apta R n s) :
    s.card≤2*29^n := by
  have h : s.card ≤ #(Regresos.imagen (5*n) (5*n)) := by
    apply card_le_card_of_injOn (iterar (5*n))
    · intro x e
      exact mem_image.mpr ⟨x,mem_range.mpr (by simpa [pow_mul] using (p.1 _ e).2),rfl⟩
    exact fun x e y f g=>r.unica p.2 x e y f g
  have g := h.trans (CuentaTreinta.imagen n)
  have := Nat.pow_le_pow_left (show 27≤29 by decide) n
  omega

def franja (n : ℕ) (s : Finset ℕ) := s.filter (fun x=>32^n≤x)

theorem siguiente (r : Regla R) (v : Carga w) (p : Apta R (n+1) s) :
    (∑ x∈franja n s, w x)+resto (n+1)≤resto n := by
  have h : (↑(franja n s).card:ℝ)≤2*29^(n+1) := by
    exact_mod_cast (card_le_card (filter_subset _ s)).trans (cantidad r p)
  calc
    _ ≤ (∑ _x∈franja n s, 1/(32:ℝ)^n)+resto (n+1) := by
      gcongr with x t
      obtain ⟨m,k⟩ := mem_filter.mp t
      exact (v.cota _ (p.1 _ m).1).trans
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast k))
    _ = (↑(franja n s).card:ℝ)*(1/32^n)+resto (n+1) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (2*29^(n+1))*(1/32^n)+resto (n+1) := by gcongr
    _ = resto n := by unfold resto;rw [pow_succ,pow_succ,div_pow];ring

theorem uno (r : Regla R) (v : Carga w) (p : Apta R (n+1) s) :
    (∑ x∈s, w x)+resto (n+1)≤(∑ x∈corta n s, w x)+resto n := by
  have g : s=corta n s ∪ franja n s := by
    ext x
    by_cases l : x<32^n
    · simp [corta,franja,l,not_le.mpr l]
    simp [corta,franja,l,le_of_not_gt l]
  have d : Disjoint (corta n s) (franja n s) := by
    exact disjoint_left.mpr (fun _ h b=>(mem_filter.mp h).2.not_ge (mem_filter.mp b).2)
  conv => lhs;lhs;rw [g,sum_union d]
  rw [add_assoc]
  exact add_le_add_right (siguiente r v p) _

theorem varias (r : Regla R) (v : Carga w) (p : Apta R m s) (l : n≤m) :
    (∑ x∈s, w x)+resto m≤(∑ x∈corta n s, w x)+resto n := by
  induction m, l using Nat.le_induction generalizing s with
  | base =>
    have g : corta n s=s := filter_true_of_mem (fun x h=>(p.1 _ h).2)
    rw [g]
  | succ k h ih =>
    have g : corta n (corta k s)=corta n s := by
      have u := Nat.pow_le_pow_right (by decide : 0<32) h
      ext; simp [corta];omega
    have t := ih (corta_apta r p (Nat.le_succ _))
    rw [g] at t
    exact (uno r v p).trans t

theorem total (r : Regla R) (v : Carga w) (p : Apta R n s) :
    (∑ x∈s, w x)+resto n≤resto 0 := by
  have u : corta 0 s=∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x h
    obtain ⟨a,t⟩ := mem_filter.mp h
    rw [pow_zero] at t
    have := (p.1 x a).1
    omega
  simpa only [u,sum_empty,zero_add] using varias r v p (Nat.zero_le n)

end CodexBColaV

#print axioms CodexBColaV.cantidad
#print axioms CodexBColaV.siguiente
#print axioms CodexBColaV.varias
#print axioms CodexBColaV.total

