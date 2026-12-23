import CodexBGrupoLogaritmico

/- Codex B · Un solo grupo puede cambiar de nombre al agrandar la
   muestra. Si existen dos clases, el porcentaje que queda fuera se
   separa de cero uniformemente sobre todos los grupos a la vez. -/
namespace CodexBUnSoloGrupo
open Filter Topology CodexBMediaComun CodexBDiscrepancia
open CodexBClaseComun CodexBGrupoLogaritmico IgualdadIdentitaria
open CodexBPruebaPorReferencia Hienas
variable {r u z D N x : ℕ} {P : ℕ → Prop} {δ : ℝ}

def Unidos (P : ℕ → Prop) := ∀ x, P x → ∀ y, P y → Identicos x y

theorem dos (p : ¬Collatz) : ∃ x, 0<x ∧ ¬Identicos x 1 := by
  by_contra! g
  exact p (fun x v=>(llega_a_1_iff x).mpr (g x v))

theorem falta_clase (g : ¬Identicos z 1) (h : Unidos P) :
    (∀ x, Clase 1 x → ¬P x) ∨ (∀ x, Clase z x → ¬P x) := by
  by_cases q : ∃ x, Clase 1 x ∧ P x
  · obtain ⟨a,r,b⟩ := q
    exact .inr fun _ t p=>g (identicos_trans (identicos_symm t)
      (identicos_trans (h _ p _ b) r))
  exact .inl fun x r t=>q ⟨x,r,t⟩

theorem hueco (p : ¬Collatz) :
    ∃ δ : ℝ, 0<δ ∧ ∀ r u : ℕ, 0<u → ∀ᶠ N in atTop,
      ∀ P, Unidos P → δ<media (sobre (fun x=>¬P x) r u) N := by
  obtain ⟨z,v,g⟩ := dos p
  obtain ⟨α,a,s⟩ := positiva (by decide : 0<1)
  obtain ⟨β,b,t⟩ := positiva v
  let δ := min α β/2
  have f : 0<min α β := lt_min s t
  have c : δ<min α β := by unfold δ;linarith
  refine ⟨δ,by unfold δ;positivity,fun r u l=>?_⟩
  filter_upwards [(a r u l).eventually_const_lt (c.trans_le (min_le_left _ _)),
    (b r u l).eventually_const_lt (c.trans_le (min_le_right _ _))] with n A B
  intro Q h
  rcases falta_clase g h with e|e
  · exact A.trans_le (CodexBDensidadCero.domina e _ _ _)
  exact B.trans_le (CodexBDensidadCero.domina e _ _ _)

theorem unidos (z D : ℕ) : Unidos (fun x=>Toca C z x D D) :=
  fun _ t _ s=>identicos_trans (identicos_symm (CodexBReferenciaDeV.encuentro t))
    (CodexBReferenciaDeV.encuentro s)

theorem uniforme (p : ¬Collatz) :
    ∃ δ : ℝ, 0<δ ∧ ∀ r u : ℕ, 0<u → ∀ᶠ N in atTop, ∀ z D, δ<fuera r u z D N := by
  obtain ⟨δ,v,h⟩ := hueco p
  refine ⟨δ,v,fun r u l=>?_⟩
  filter_upwards [h r u l] with N q
  exact fun z D=>q _ (unidos z D)

def CasiTodo (r u : ℕ) := ∀ ε : ℝ, 0<ε → ∀ B : ℕ, ∃ N>B,
  ∃ i<N, fuera r u (r+u*i) (reloj (r+u*N)) N<ε

theorem criterio (v : 0<r) (l : 0<u) : Collatz ↔ CasiTodo r u := by
  constructor
  · intro g ε p B
    have q := plazo_comun g v r l
    obtain ⟨N,k,h⟩ := ((eventually_gt_atTop B).and (q.eventually_lt_const p)).exists
    exact ⟨N,k,0,by omega,by simpa using h⟩
  intro h
  by_contra g
  obtain ⟨δ,p,a⟩ := uniforme g
  obtain ⟨B,b⟩ := eventually_atTop.mp (a r u l)
  obtain ⟨N,t,i,_,s⟩ := h δ p B
  exact (b N t.le _ _).not_ge s.le

theorem arbitrario (l : 0<u) (q : ∀ ε : ℝ, 0<ε → ∀ B : ℕ, ∃ N>B,
    ∃ P, Unidos P ∧ media (sobre (fun x=>¬P x) r u) N<ε) : Collatz := by
  by_contra g
  obtain ⟨δ,p,h⟩ := hueco g
  obtain ⟨B,b⟩ := eventually_atTop.mp (h r u l)
  obtain ⟨N,t,P,f,s⟩ := q δ p B
  exact (b N t.le P f).not_ge s.le

theorem vortices (b s : ℕ) (l : 0<s) :
    Collatz ↔ CasiTodo (6*b+4) (6*s) := criterio (by omega) (by omega)

theorem parejas_de_parejas : Collatz ↔ CasiTodo 22 54 := criterio (by decide) (by decide)

end CodexBUnSoloGrupo
#print axioms CodexBUnSoloGrupo.hueco
#print axioms CodexBUnSoloGrupo.uniforme
#print axioms CodexBUnSoloGrupo.criterio
#print axioms CodexBUnSoloGrupo.arbitrario
#print axioms CodexBUnSoloGrupo.vortices
#print axioms CodexBUnSoloGrupo.parejas_de_parejas
