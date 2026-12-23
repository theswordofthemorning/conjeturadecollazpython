import CodexBReglasDeDecision
import CodexBFronteraClase
import CodexBUnSoloGrupo

/- Codex B · El blanco puede ser la clase global o una pregunta
   decidible con un presupuesto logarítmico. Se considera cualquier
   regla sobre los datos y se permite reelegirla en cada corte. -/
namespace CodexBBarreraPorDestino
open Filter Topology IgualdadIdentitaria Hienas
open CodexBDatosPeriodicos CodexBReglasDeDecision CodexBClaseComun
open CodexBMediaComun CodexBDiscrepancia CodexBGrupoLogaritmico
open CodexBMezclaPeriodica (restringe)
open scoped Classical
variable {α : Type} {f : ℕ → α} {B : ℕ → Prop} {r u z : ℕ}

def Distingue (f : ℕ → α) (B : ℕ → Prop) :=
  ∀ ε:ℝ, 0<ε → ∀ M:ℕ, ∃ N>M, ∃ A, coste f B A N<ε

theorem intermedia (g : ¬Collatz) (a : 0<z) :
    ∃ μ, Comun (Clase z) μ ∧ 0<μ ∧ μ<1 := by
  by_cases t : Identicos z 1
  · obtain ⟨x,b,v⟩ := CodexBUnSoloGrupo.dos g
    exact CodexBFronteraClase.intermedia a b
      (fun h=>v (identicos_trans (identicos_symm h) t))
  exact CodexBFronteraClase.intermedia a (by decide : 0<1) t

theorem doble (g : ¬Collatz) (a : 0<z) :
    ∃ η:ℝ, 0<η ∧ ∀ r u, 0<u → ∀ (β : Type) (F : ℕ → β), Aproximable F →
      ∀ᶠ N in atTop, ∀ A, η<coste F (sobre (Clase z) r u) A N ∧
        η<coste F (sobre (SeUne z) r u) A N := by
  obtain ⟨μ,c,p,q⟩ := intermedia g a
  let η := min μ (1-μ)/2
  have w : 0<min μ (1-μ) := lt_min p (by linarith)
  have e : 0<η := by unfold η;positivity
  refine ⟨η,e,fun r u t β F h=>?_⟩
  filter_upwards [pared h (restringe c r t) e,pared h (restringe (masa a c) r t) e] with N v b
  intro A
  have k : η=min μ (1-μ)-η := by unfold η;ring
  rw [k]
  exact ⟨v A,b A⟩

theorem sencillo (h : Comun (fun x=>¬B x) 0) (r : ℕ) (l : 0<u) (F : ℕ → α) :
    Distingue F (sobre B r u) := by
  intro ε e M
  obtain ⟨N,b,t⟩ := ((eventually_gt_atTop M).and ((h r u l).eventually_lt_const e)).exists
  refine ⟨N,b,fun _=>True,?_⟩
  have v : discrepa (sobre B r u) (CodexBLeyDeUnaTabla.dato F (fun _=>True))=
      sobre (fun x=>¬B x) r u := by
    funext i
    simp [discrepa,CodexBLeyDeUnaTabla.dato,sobre]
  rwa [coste,v]

theorem criterio (p : Aproximable f) (a : 0<z) (r : ℕ) (l : 0<u) :
    (Collatz ↔ Distingue f (sobre (Clase z) r u)) ∧
    (Collatz ↔ Distingue f (sobre (SeUne z) r u)) := by
  by_cases g : Collatz
  · have v : ∀ᶠ x in atTop, Clase z x := by
      filter_upwards [eventually_gt_atTop 0] with x b
      exact identicos_trans ((llega_a_1_iff _).mp (g x b))
        (identicos_symm ((llega_a_1_iff _).mp (g z a)))
    exact ⟨iff_of_true g (sencillo (CodexBCasiEnClase.eventualmente v) r l f),
      iff_of_true g (sencillo (termina g a) r l f)⟩
  obtain ⟨η,e,h⟩ := doble g a
  obtain ⟨M,t⟩ := eventually_atTop.mp (h r u l α f p)
  refine ⟨iff_of_false g (fun v=>?_),iff_of_false g (fun v=>?_)⟩
  · obtain ⟨N,b,A,w⟩ := v η e M
    exact ((t N b.le A).1.not_ge w.le)
  obtain ⟨N,b,A,w⟩ := v η e M
  exact ((t N b.le A).2.not_ge w.le)

end CodexBBarreraPorDestino

#print axioms CodexBBarreraPorDestino.intermedia
#print axioms CodexBBarreraPorDestino.doble
#print axioms CodexBBarreraPorDestino.criterio
