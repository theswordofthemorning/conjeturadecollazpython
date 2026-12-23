import CodexBHojaV

/- Codex B · Solo se admiten impares múltiplos de tres que aún no
   han tocado la vuelta 1,2. El peso 3/(3x+1) divide por 64 bajo
   el cambio x ↦ 64x+21. -/
namespace CodexBReglasHojas
open Salidas Finset CodexBReglaV CodexBColaV CodexBMedidaV CodexBCancelarV
open CodexBCancelarTotal CodexBEntrada CodexBSincronia CodexBHojaV
open CodexBSumaSincrona IgualdadIdentitaria CodexBIdentidad
variable {s : Finset ℕ} {x y n m : ℕ} {R : ℕ → Finset ℕ → Prop}

def Activas (R : ℕ → Finset ℕ → Prop) (d : ℕ) (s : Finset ℕ) :=
  R d s ∧ ∀ x∈s, Hoja x ∧ 2< iterar d x

noncomputable def peso (x : ℕ) : ℝ := 3/(3*x+1)
noncomputable def larga := limite (Activas Cancela) peso
noncomputable def corta := limite (Activas Reloj) peso

theorem precio (x : ℕ) : 0<peso x := by unfold peso;positivity

theorem carga : Carga peso := by
  refine ⟨fun _ _=>(precio _).le,?_⟩
  intro x h
  rw [peso,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem cambio (x : ℕ) : peso (otra x)=peso x/64 := by
  unfold peso otra
  push_cast
  rw [show (3:ℝ)*(64*x+21)+1=(3*x+1)*64 by ring,div_mul_eq_div_div]

theorem geometrica (x n : ℕ) : peso (cadena x n)=peso x*(1/64:ℝ)^n := by
  induction n with
  | zero => simp [cadena]
  | succ n h =>
    rw [show cadena x (n+1)=otra (cadena x n) by rw [cadena,Function.iterate_succ_apply'];rfl,
      cambio,h,pow_succ]
    ring

theorem atras (p : 2< iterar m x) (q : n≤m) : 2< iterar n x := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le q
  rw [sumar] at p
  clear q
  induction d with
  | zero => exact p
  | succ d h =>
    rw [CodexBVisita.paso] at p
    apply h
    unfold T at p
    split at p <;> omega

theorem regla (r : Regla R) : Regla (Activas R) := by
  refine ⟨fun d=>⟨r.vacia _,by simp⟩,?_,fun _ _ p=>r.unica p.1⟩
  exact fun _ _ _ _ p t h=>⟨r.menos p.1 t h,
    fun x g=>⟨(p.2 _ (t g)).1,atras (p.2 _ (t g)).2 h⟩⟩

theorem fuera (p : 0<x) : ¬Identicos x 1 ↔ ∀ d, 2< iterar d x := by
  constructor
  · intro f d
    by_contra! m
    have q := BasesPadres.positivo d x p
    rcases show iterar d x=1 ∨ iterar d x=2 by omega with h|h
    · exact f ((shortcut _ _).mpr ⟨d,0,h⟩)
    exact f ((shortcut _ _).mpr ⟨d,1,h⟩)
  rintro h t
  obtain ⟨d,e⟩ := llega uno t
  have := h d
  omega

theorem hojas (p : Fija (Activas R) s) (u : x∈s) : Hoja x := (p.2 0).2 _ u |>.1

theorem nadie (p : Fija (Activas R) s) (u : x∈s) : ¬Identicos x 1 :=
  (fuera (p.1 _ u)).mpr (fun d=>((p.2 d).2 x u).2)

theorem olvida (p : Fija (Activas R) s) : Fija R s := ⟨p.1,fun d=>(p.2 d).1⟩

theorem cero (r : Regla R) : 0≤limite (Activas R) peso := by
  have g : Fija (Activas R) ∅ := ⟨by simp,(regla r).vacia⟩
  simpa [valor] using debajo (regla r) carga g

theorem sin_nadie (h : ∀ s, Fija (Activas R) s → s=∅) (r : Regla R) :
    limite (Activas R) peso=0 := by
  refine le_antisymm (csSup_le ⟨_,∅,⟨by simp,(regla r).vacia⟩,rfl⟩ ?_) (cero r)
  rintro _ ⟨s,g,rfl⟩
  simp [h s g,valor]

end CodexBReglasHojas

#print axioms CodexBReglasHojas.cambio
#print axioms CodexBReglasHojas.geometrica
#print axioms CodexBReglasHojas.regla
#print axioms CodexBReglasHojas.fuera

