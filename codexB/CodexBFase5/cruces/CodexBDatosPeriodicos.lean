import CodexBIndependencia

/- Codex B · Observaciones que pueden leerse, con error arbitrariamente
   pequeño en densidad, en una tabla finita de residuos. Se admite un
   valor tan complejo como una función completa de todos los relojes. -/
namespace CodexBDatosPeriodicos
open Finset Filter Topology CodexBPeriodicas CodexBDiscrepancia CodexBMediaComun
open scoped Classical
variable {α β γ : Type} {f g : ℕ → α} {v : ℕ → β} {m n N r u : ℕ} {ε η : ℝ}

def Tabla (m : ℕ) (f : ℕ → α) := ∀ ⦃i j : ℕ⦄, i ≡ j [MOD m] → f i=f j
def dif (f g : ℕ → α) (x : ℕ) := f x≠g x
def Ajuste (f g : ℕ → α) (ε : ℝ) :=
  ∀ᶠ N in atTop, (cuenta (dif f g) N:ℝ) ≤ ε*N
def Aproximable (f : ℕ → α) :=
  ∀ ε : ℝ, 0<ε → ∃ m g, 0<m ∧ Tabla m g ∧ Ajuste f g ε

theorem sube {P Q : ℕ → Prop} (p : ∀ x, P x → Q x) (N : ℕ) : cuenta P N≤cuenta Q N := by
  apply card_le_card
  exact fun _ h=>mem_filter.mpr ⟨(mem_filter.mp h).1,p _ (mem_filter.mp h).2⟩

theorem combina {P Q R : ℕ → Prop} (p : ∀ x, R x → P x ∨ Q x)
    (a : ∀ᶠ N in atTop, (cuenta P N : ℝ)≤ε*N)
    (b : ∀ᶠ N in atTop, (cuenta Q N : ℝ)≤η*N) :
    ∀ᶠ N in atTop, (cuenta R N : ℝ)≤(ε+η)*N := by
  refine (a.and b).mono (fun N h=>?_)
  rw [add_mul]
  exact le_trans (by exact_mod_cast aproxima p N :
    (cuenta R N:ℝ)≤cuenta P N+cuenta Q N) (add_le_add h.1 h.2)

theorem periodico (a : 0<m) (p : Tabla m f) : Aproximable f := by
  intro ε h
  refine ⟨m,f,a,p,Eventually.of_forall (fun N=>?_)⟩
  have z : cuenta (dif f f) N=0 := by simp [cuenta,dif]
  rw [z,Nat.cast_zero]
  positivity

theorem residuo (p : 0<m) : Aproximable (fun i=>i%m) :=
  periodico p (fun _ _ e=>e)

theorem constante (b : α) : Aproximable (fun _=>b) :=
  periodico (m:=1) (by decide) (fun _ _ _=>rfl)

theorem aplica (a : Aproximable f) (w : α → β) : Aproximable (fun i=>w (f i)) := by
  intro ε h
  obtain ⟨m,g,b,p,q⟩ := a ε h
  refine ⟨m,fun i=>w (g i),b,fun _ _ e=>congrArg w (p e),?_⟩
  refine q.mono (fun N t=>le_trans ?_ t)
  exact Nat.cast_le.mpr (sube (fun _ r s=>r (congrArg w s)) _)

theorem dos (a : Aproximable f) (b : Aproximable v) (w : α → β → γ) :
    Aproximable (fun i=>w (f i) (v i)) := by
  intro ε h
  obtain ⟨m,g,c,p,q⟩ := a (ε/2) (by positivity)
  obtain ⟨n,y,d,t,u⟩ := b (ε/2) (by positivity)
  refine ⟨m*n,fun i=>w (g i) (y i),Nat.mul_pos c d,fun i j e=>?_,?_⟩
  · exact congrArg₂ w (p (e.of_dvd (dvd_mul_right _ _))) (t (e.of_dvd (dvd_mul_left _ _)))
  have z : ∀ x, dif (fun i=>w (f i) (v i)) (fun i=>w (g i) (y i)) x →
      dif f g x ∨ dif v y x := by
    intro x k
    by_contra! r
    simp only [dif,ne_eq,not_not] at r
    exact k (congrArg₂ w r.1 r.2)
  simpa only [Ajuste,add_halves] using combina z q u

theorem limite (a : ∀ ε:ℝ, 0<ε → ∃ g, Aproximable g ∧ Ajuste f g ε) :
    Aproximable f := by
  intro ε h
  obtain ⟨g,b,p⟩ := a (ε/2) (by positivity)
  obtain ⟨n,y,c,t,q⟩ := b (ε/2) (by positivity)
  refine ⟨n,y,c,t,?_⟩
  have z (x : ℕ) (k : dif f y x) : dif f g x ∨ dif g y x :=
    or_iff_not_imp_left.mpr (fun e j=>k ((of_not_not e).trans j))
  simpa only [Ajuste,add_halves] using combina z p q

end CodexBDatosPeriodicos

#print axioms CodexBDatosPeriodicos.periodico
#print axioms CodexBDatosPeriodicos.aplica
#print axioms CodexBDatosPeriodicos.dos
#print axioms CodexBDatosPeriodicos.limite
