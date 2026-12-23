import CodexBBrechaFinita

/- Codex B · Un contraejemplo pequeño fuerza una diferencia positiva
   entre las dos sumas aun cuando sea atraído por un ciclo ajeno. -/
namespace CodexBDetectaHoja
open Salidas Finset CodexBCancelarV CodexBHojaV CodexBReglasHojas
open CodexBColaV CodexBMedidaV CodexBComparaHojas CodexBIgualdadV
open IgualdadIdentitaria
open CodexBReglaV hiding corta
variable {x y N : ℕ}

theorem descenso (p : 0<x) : ∃ y, y%2=1 ∧ y≤x ∧ Identicos x y := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases q : x%2=1
    · exact ⟨x,q,le_rfl,identicos_refl _⟩
    have t : T x=x/2 := by unfold T;split <;> omega
    obtain ⟨y,h,l,g⟩ := ih (T x) (by omega) (by omega)
    exact ⟨y,h,by omega,identicos_trans (QuinceMenos.adelante 1 x) g⟩

theorem lider (p : Hoja y) (h : ¬Identicos y 1) : peso y≤corta := by
  have q : 0<y := by unfold Hoja at p;omega
  have m : Fija (Activas Reloj) {y} := by
    refine ⟨by simpa,fun d=>⟨?_,?_⟩⟩
    · simp [Reloj]
    simpa using (show Hoja y ∧ 2< iterar d y from ⟨p,(fuera q).mp h d⟩)
  simpa [valor,corta] using debajo (regla debil) carga m

noncomputable def umbral (N : ℕ) : ℝ := 3/(48*N+16)

theorem peso_minimo (p : 0<x) (l : x≤N) (g : ¬Identicos x 1) : umbral N≤corta := by
  obtain ⟨a,u,b,k⟩ := descenso p
  obtain ⟨y,t,f,e⟩ := hay u
  have h := lider t (fun r=>g (identicos_trans k (identicos_trans f r)))
  apply le_trans _ h
  unfold umbral peso
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have r : (y:ℝ)≤16*N+5 := by exact_mod_cast (show y≤16*N+5 by omega)
  linarith only [r]

theorem asintotica (p : 0<x) (l : x≤N) (g : ¬Identicos x 1) :
    umbral N/64≤corta-larga := by
  linarith only [peso_minimo p l g,brecha]

theorem finita (p : 0<x) (l : x≤N) (g : ¬Identicos x 1) (n : ℕ) :
    umbral N≤65*diferencia (n+2)+resto n :=
  (peso_minimo p l g).trans (CodexBBrechaFinita.cota n)

theorem certificado (n : ℕ) (h : 65*diferencia (n+2)+resto n<umbral N) :
    ∀ x, 0<x → x≤N → Identicos x 1 := by
  intro x p l
  by_contra g
  exact h.not_ge (finita p l g n)

end CodexBDetectaHoja

#print axioms CodexBDetectaHoja.peso_minimo
#print axioms CodexBDetectaHoja.asintotica
#print axioms CodexBDetectaHoja.finita
#print axioms CodexBDetectaHoja.certificado

