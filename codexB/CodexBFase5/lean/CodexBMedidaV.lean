import CodexBColaV

/- Codex B · El máximo ponderado con su reserva decrece. El límite
   es exactamente el supremo sobre las listas finitas que pasan la
   regla a todo plazo. El paso de un plazo a todos no es uniforme. -/
namespace CodexBMedidaV
open Salidas Finset CodexBReglaV CodexBColaV Filter Topology
variable {s t : Finset ℕ} {n m : ℕ} {R : ℕ → Finset ℕ → Prop} {w : ℕ → ℝ}

noncomputable def valor (w : ℕ → ℝ) (s : Finset ℕ) := ∑ x∈s, w x
noncomputable def maximo (R : ℕ → Finset ℕ → Prop) (w : ℕ → ℝ) (n : ℕ) :=
  sSup (valor w '' {s | Apta R n s})
noncomputable def techo (R : ℕ → Finset ℕ → Prop) (w : ℕ → ℝ) (n : ℕ) :=
  maximo R w n + resto n
noncomputable def limite (R : ℕ → Finset ℕ → Prop) (w : ℕ → ℝ) :=
  sSup (valor w '' {s | Fija R s})

theorem testigo (r : Regla R) (w : ℕ → ℝ) (n : ℕ) :
    ∃ s, Apta R n s ∧ maximo R w n=valor w s := by
  have f : {s | Apta R n s}.Finite := (finita n).subset (fun _ h=>h.1)
  have g : (valor w '' {s | Apta R n s}).Nonempty :=
    ⟨_,∅,⟨by simp [Cabe],r.vacia _⟩,rfl⟩
  obtain ⟨s,h,e⟩ := g.csSup_mem (f.image (valor w))
  exact ⟨s,h,e.symm⟩

theorem domina (w : ℕ → ℝ) (p : Apta R n s) : valor w s≤maximo R w n := by
  have f : {s | Apta R n s}.Finite := (finita n).subset (fun _ h=>h.1)
  exact le_csSup (f.image (valor w)).bddAbove ⟨s,p,rfl⟩

theorem decrece (r : Regla R) (v : Carga w) : Antitone (techo R w) := by
  intro n m l
  obtain ⟨s,p,e⟩ := testigo r w m
  rw [techo,techo,e]
  exact (varias r v p l).trans (add_le_add_left (domina w (corta_apta r p l)) _)

theorem cubre (r : Regla R) (v : Carga w) (f : Fija R s) (n : ℕ) :
    valor w s≤techo R w n := by
  obtain ⟨N,h⟩ := pronto f
  apply le_trans _ (decrece r v (Nat.le_add_left n N))
  exact (domina w (h (N+n) (by omega))).trans (le_add_of_nonneg_right (positivo _).le)

theorem debajo (r : Regla R) (v : Carga w) (f : Fija R s) : valor w s≤limite R w := by
  apply le_csSup _ (show valor w s∈valor w '' {s | Fija R s} from ⟨s,f,rfl⟩)
  refine ⟨techo R w 0,?_⟩
  rintro _ ⟨u,t,rfl⟩
  exact cubre r v t _

theorem acota (r : Regla R) (v : Carga w) (n : ℕ) : limite R w≤techo R w n := by
  apply csSup_le (show (valor w '' {s | Fija R s}).Nonempty from
    ⟨_,∅,⟨by simp,r.vacia⟩,rfl⟩)
  rintro _ ⟨s,h,rfl⟩
  exact cubre r v h _

theorem superior (r : Regla R) (v : Carga w) (n : ℕ) :
    ∀ᶠ m in atTop, techo R w m≤limite R w+resto n := by
  obtain ⟨N,f⟩ := resuelve r n
  filter_upwards [eventually_ge_atTop (max N n)] with m l
  obtain ⟨s,p,h⟩ := testigo r w m
  obtain ⟨a,b⟩ := corta_apta r p ((le_max_right _ _).trans l)
  have z := f _ ((le_max_left _ _).trans l) _ a (r.menos p.2 (filter_subset _ _) le_rfl)
  rw [techo,h]
  exact (varias r v p ((le_max_right _ _).trans l)).trans (add_le_add_left (debajo r v z) _)

theorem converge (r : Regla R) (v : Carga w) : Tendsto (techo R w) atTop (𝓝 (limite R w)) := by
  refine tendsto_order.mpr ⟨fun _ l=>Eventually.of_forall (fun n=>l.trans_le (acota r v n)),?_⟩
  intro x l
  obtain ⟨n,q⟩ := (agota.eventually (gt_mem_nhds (sub_pos.mpr l))).exists
  filter_upwards [superior r v n] with m h
  exact h.trans_lt (by linarith only [q])

theorem exacto (r : Regla R) (v : Carga w) : Tendsto (maximo R w) atTop (𝓝 (limite R w)) := by
  simpa only [techo,add_sub_cancel_right,sub_zero] using (converge r v).sub agota

end CodexBMedidaV

#print axioms CodexBMedidaV.testigo
#print axioms CodexBMedidaV.decrece
#print axioms CodexBMedidaV.acota
#print axioms CodexBMedidaV.converge
#print axioms CodexBMedidaV.exacto

