import CodexBMedidaV

/- Codex B · Una sola masa límite para los ciclos y las fugas.
   El exceso sobre la vuelta 1,2 es cero exactamente bajo Collatz. -/
namespace CodexBDefectoV
open Salidas Finset CodexBReglaV CodexBColaV CodexBMedidaV CodexBCancelarV
open CodexBCancelarTotal CodexBEntrada IgualdadIdentitaria Filter Topology
variable {s : Finset ℕ} {x n : ℕ} {w : ℕ → ℝ}

theorem inicial : Fija Cancela {1,2} := by
  refine ⟨by simp,bucle ?_⟩
  simp only [mem_insert,mem_singleton]
  rintro x (rfl|rfl)
  · exact uno
  exact dos

theorem extra (h : ¬Collatz) : ∃ x, 2<x ∧ x%2=1 ∧ Fija Cancela (insert x {1,2}) := by
  obtain ⟨x,t,g,f,l⟩ := ajeno h
  have d : ∀ a∈({x} : Finset ℕ), ∀ b∈({1,2} : Finset ℕ), ¬Identicos a b := by
    simp only [mem_singleton,mem_insert]
    rintro _ rfl b (rfl|rfl)
    · exact f
    exact fun k=>f (identicos_trans k (QuinceMenos.adelante 1 2))
  have r := une l inicial.2 d
  rw [show ({x}∪{1,2} : Finset ℕ)=insert x {1,2} by ext;simp;tauto] at r
  exact ⟨x,t,g,by simp;omega,r⟩

theorem cota (p : Carga w) : w 1+w 2≤limite Cancela w := by
  simpa [valor] using debajo fuerte p inicial

theorem exacto (p : Carga w) (g : ∀ x, 2<x → x%2=1 → 0<w x) :
    Collatz ↔ limite Cancela w=w 1+w 2 := by
  constructor
  · intro f
    refine le_antisymm (csSup_le ⟨_,{1,2},inicial,rfl⟩ ?_) (cota p)
    rintro _ ⟨s,h,rfl⟩
    have l : s ⊆ ({1,2} : Finset ℕ) := by
      intro x a
      have q := h.1 _ a
      have t := solo h.2 a ((llega_a_1_iff _).mp (f x q))
      simp;omega
    have y := sum_le_sum_of_subset_of_nonneg (f:=w) l (fun x h _=>p.no_neg _ (inicial.1 _ h))
    simpa [valor] using y
  intro h
  by_contra t
  obtain ⟨x,l,q,b⟩ := extra t
  have m := debajo fuerte p b
  have n : x∉({1,2} : Finset ℕ) := by simp;omega
  rw [h,valor,sum_insert n] at m
  simp only [sum_insert (by decide : (1:ℕ)∉({2}:Finset ℕ)),sum_singleton] at m
  exact (g _ l q).not_ge (by linarith only [m])

noncomputable def inversa (x : ℕ) : ℝ := 1/x
noncomputable def coste (x : ℕ) : ℝ := if x%2=1 then Real.log (1+1/(3*x)) else 0

theorem racional : Carga inversa :=
  ⟨fun _ _=>by unfold inversa;positivity,fun _ _=>le_rfl⟩

theorem logaritmo : Carga coste := by
  constructor
  · intro x p
    unfold coste
    split
    · exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    exact le_rfl
  intro x p
  unfold coste
  split
  · apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    rw [add_sub_cancel_left]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) x])
  positivity

theorem tres_medios : Collatz ↔ limite Cancela inversa=3/2 := by
  have g := exacto racional (fun x l _=>by
    unfold inversa
    have : 0<x := by omega
    positivity)
  rwa [show inversa 1+inversa 2=3/2 by norm_num [inversa]] at g

theorem cuatro_tercios : Collatz ↔ limite Cancela coste=Real.log (4/3) := by
  have g := exacto logaritmo (fun x l q=>by
    have p : 0<x := by omega
    exact (by rw [coste,ite_eq_left q];exact Real.log_pos (lt_add_of_pos_right _ (by positivity))))
  rw [show coste 1=Real.log (4/3) by norm_num [coste],show coste 2=0 by norm_num [coste],
    add_zero] at g
  exact g

theorem criterio : Collatz ↔
    Tendsto (techo Cancela inversa) atTop (𝓝 (3/2)) := by
  rw [tres_medios]
  exact ⟨fun h=>h ▸ converge fuerte racional,fun t=>tendsto_nhds_unique (converge fuerte racional) t⟩

end CodexBDefectoV

#print axioms CodexBDefectoV.extra
#print axioms CodexBDefectoV.exacto
#print axioms CodexBDefectoV.tres_medios
#print axioms CodexBDefectoV.cuatro_tercios
#print axioms CodexBDefectoV.criterio

