import CodexBEscalaFechaPeso

/- Codex B · Cálculo de excepciones de densidad natural cero en cada
   progresión. Aquí no se pide que la suma armónica sea finita. -/
namespace CodexBCasiEnClase
open CodexBMediaComun CodexBClaseComun CodexBDiscrepancia CodexBPeriodicas
open CodexBDensidadGao (indicador)
open Filter Topology Finset
open scoped Classical
noncomputable section
variable {z : ℕ} {P Q : ℕ → Prop}

def Casi (z : ℕ) (P : ℕ → Prop) := Comun (fun x=>Clase z x ∧ ¬P x) 0

theorem complemento (h : Tendsto (media P) atTop (𝓝 1)) :
    Comun (fun i=>¬P i) 0 := by
  have a := (tendsto_const_nhds (x:=(1:ℝ))).sub h
  rw [sub_self] at a
  let F := fun i=>¬P i
  have b : Tendsto (media F) atTop (𝓝 0) := by
    apply a.congr'
    filter_upwards [eventually_ge_atTop 1] with n p
    have v : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
    have u := card_filter_add_card_filter_not (s:=range n) P
    rw [card_range] at u
    have q : (((range n).filter P).card:ℝ)+((range n).filter (fun i=>¬P i)).card=n :=
      by exact_mod_cast u
    unfold media cuenta F
    field_simp
    apply sub_eq_iff_eq_add'.mpr
    refine q.symm.trans ?_
    congr 4
  rw [←CodexBClaseReloj.media] at b
  intro r u k
  rw [←CodexBClaseReloj.media]
  have v := CodexBMediaProgresion.restringe
    (f:=indicador F) (by intro i;unfold indicador;split <;> simp) b k r
  simp only [add_comm (u*_) r] at v
  exact v

theorem eventualmente (h : ∀ᶠ x in atTop, P x) : Comun (fun i=>¬P i) 0 := by
  apply complemento
  obtain ⟨N,r⟩ := eventually_atTop.mp h
  have q : Tendsto (fun n:ℕ=>1-(N:ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop
      (N:ℝ) |>.const_sub 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' q tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n g l
    have s : Ico N n ⊆ (range n).filter P := by
      intro i b
      exact mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp b).2,r i (mem_Ico.mp b).1⟩
    have e := card_le_card s
    rw [Nat.card_Ico] at e
    have p : 0<(n:ℝ) := by exact_mod_cast l
    unfold media
    rw [←div_self p.ne',←sub_div,←Nat.cast_sub g]
    exact div_le_div_of_nonneg_right (by exact_mod_cast e) p.le
  filter_upwards [eventually_gt_atTop 0] with n l
  exact (div_le_one (by exact_mod_cast l : (0:ℝ)<n)).mpr (by exact_mod_cast menor P n)

theorem Casi.desde (h : Casi z P) (e : ∀ᶠ x in atTop, Clase z x → P x → Q x) :
    Casi z Q := by
  apply CodexBDensidadCero.menor (CodexBDensidadCero.union h (eventualmente e))
  rintro x ⟨a,b⟩
  by_cases t : P x
  · exact Or.inr (fun f=>b (f a t))
  exact Or.inl ⟨a,t⟩

theorem Casi.para (h : Casi z P) (e : ∀ x, Clase z x → P x → Q x) : Casi z Q :=
  h.desde (Eventually.of_forall e)

theorem Casi.y (h : Casi z P) (t : Casi z Q) : Casi z (fun x=>P x ∧ Q x) := by
  apply CodexBDensidadCero.menor (CodexBDensidadCero.union h t)
  rintro i ⟨a,b⟩
  by_cases q : P i
  · exact Or.inr ⟨a,fun u=>b ⟨q,u⟩⟩
  exact Or.inl ⟨a,q⟩

theorem Casi.relativa (h : Casi z P) (v : 0<z) (r u : ℕ) (l : 0<u) :
    Tendsto (CodexBClaseReloj.proporcion (fun x=>Clase z x ∧ ¬P x) (Clase z) r u)
      atTop (𝓝 0) := CodexBDensidadCero.relativa v h r u l

theorem Casi.existe (h : Casi z P) (v : 0<z) : ∃ x, Clase z x ∧ P x := by
  obtain ⟨μ,t,u⟩ := positiva v
  by_contra! a
  have e : (fun x=>Clase z x ∧ ¬P x)=Clase z :=
    funext fun x=>propext ⟨And.left,fun b=>⟨b,a x b⟩⟩
  unfold Casi at h
  rw [e] at h
  exact u.ne (tendsto_nhds_unique (h 0 1 (by decide)) (t 0 1 (by decide)))

end
end CodexBCasiEnClase
#print axioms CodexBCasiEnClase.complemento
#print axioms CodexBCasiEnClase.eventualmente
#print axioms CodexBCasiEnClase.Casi.relativa
#print axioms CodexBCasiEnClase.Casi.existe
