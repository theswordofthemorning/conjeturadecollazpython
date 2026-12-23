import CodexBBrechaCiclo

/- Codex B · Convergencia en densidad dentro de la clase en toda
   progresión de paso positivo. La positividad excluye dos tasas. -/
namespace CodexBTricotomiaMargen
open CodexBEscalaCiclo CodexBMargenMinimo CodexBCasiEnClase CodexBEscalaFechaPeso
open CodexBEntrada (Repite)
open CodexBClaseComun CodexBRelojCiclico Real Filter Topology IgualdadIdentitaria
noncomputable section
variable {z x : ℕ} {a b p q : ℝ} {P Q : ℕ → Prop}

theorem incompatible (v : 0<z) (h : Casi z P) (g : Casi z Q)
    (e : ∀ x, 1<x → P x → Q x → False) : False := by
  have f : Casi z (fun _=>False) := by
    apply (h.y g).desde
    filter_upwards [eventually_gt_atTop 1] with n k
    exact fun _ u=>e n k u.1 u.2
  exact (f.existe v).choose_spec.2

theorem inferior (h : Tasa z p) (u : a<p) :
    Casi z (fun x=>a*log x<escala*minimo z x) := by
  have r : 0<(p-a)/2 := by linarith
  apply (h _ r).desde
  filter_upwards [eventually_gt_atTop 1] with n k
  intro _ t
  have b := (abs_le.mp t).1
  have s := mul_pos r (log_pos (show 1<(n:ℝ) by exact_mod_cast k))
  linarith only [b,s]

theorem superior (h : Tasa z p) (u : p<a) :
    Casi z (fun x=>escala*minimo z x<a*log x) := by
  have r : 0<(a-p)/2 := by linarith
  apply (h _ r).desde
  filter_upwards [eventually_gt_atTop 1] with n k
  intro _ t
  have b := (abs_le.mp t).2
  have s := mul_pos r (log_pos (show 1<(n:ℝ) by exact_mod_cast k))
  linarith only [b,s]

theorem unica (v : 0<z) (h : Tasa z p) (g : Tasa z q) : p=q := by
  have aux (u w : ℝ) (r : Tasa z u) (s : Tasa z w) (t : u<w) : False :=
    incompatible v (superior r (show u<(u+w)/2 by linarith))
      (inferior s (show (u+w)/2<w by linarith)) (fun _ _ a b=>a.not_ge b.le)
  exact le_antisymm (le_of_not_gt (aux q p g h)) (le_of_not_gt (aux p q h g))

theorem otro (v : 0<z) (r : Repite z) (g : ¬Identicos z 1) :
    ∃ q : ℝ, Tasa z q ∧ 1/8<q ∧ q<1/5 := by
  obtain ⟨s,p⟩ := CodexBVueltaAtajo.repeticion r
  exact ⟨_,ciclo v p,CodexBBrechaCiclo.separa v p g⟩

theorem tres (v : 0<z) :
    (Identicos z 1 ∧ Tasa z 0) ∨
    (Repite z ∧ ¬Identicos z 1 ∧ ∃ q : ℝ, Tasa z q ∧ 1/8<q ∧ q<1/5) ∨
    (¬Repite z ∧ Tasa z 2) := by
  by_cases g : Identicos z 1
  · exact .inl ⟨g,uno v g⟩
  by_cases r : Repite z
  · exact .inr (.inl ⟨r,g,otro v r g⟩)
  exact .inr (.inr ⟨r,fuga_tasa r⟩)

theorem cero (v : 0<z) : Tasa z 0 ↔ Identicos z 1 := by
  refine ⟨fun f=>?_,uno v⟩
  rcases tres v with ⟨r,_⟩|⟨_,_,q,h,k,_⟩|⟨_,h⟩
  · exact r
  · linarith [unica v f h]
  linarith [unica v f h]

theorem escapa (v : 0<z) : Tasa z 2 ↔ ¬Repite z := by
  refine ⟨fun f=>?_,fuga_tasa⟩
  rcases tres v with ⟨_,h⟩|⟨_,_,q,h,_,k⟩|⟨r,_⟩
  · linarith [unica v f h]
  · linarith [unica v f h]
  exact r

theorem aumenta (v : 0<z) (b : ℕ) : Casi z (fun x=>b<minimo z x) := by
  apply CodexBDensidadCero.menor (CodexBDesfasesAcotados.comun v b)
  exact fun _ t=>(banda t.1).mp (le_of_not_gt t.2)

end
end CodexBTricotomiaMargen
#print axioms CodexBTricotomiaMargen.unica
#print axioms CodexBTricotomiaMargen.tres
#print axioms CodexBTricotomiaMargen.cero
#print axioms CodexBTricotomiaMargen.escapa
#print axioms CodexBTricotomiaMargen.aumenta
