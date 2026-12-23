import CodexBCorrespondencia

/- Codex B · Primer sitio estrictamente por encima de un techo finito.
   La salida es única si existe. Una órbita confinada no tiene salida. -/
namespace CodexBPrimerExceso
open Salidas CodexBIdentidad CodexBVisita CodexBFila
variable {x y z t b c i j k : ℕ}

inductive Sale (b : ℕ) : ℕ → ℕ → Prop where
  | fuera {x : ℕ} (h : b<x) : Sale b x x
  | dentro {x y : ℕ} (h : x≤b) (r : Sale b (T x) y) : Sale b x y

def Lider (b y x : ℕ) : Prop :=
  0<x ∧ x≤b ∧ Sale b x y ∧ ∀ z, 0<z → z<x → ¬Sale b z y
def Activo (b x : ℕ) : Prop := ∃ y, Lider b y x
def SaleDeLista (b x : ℕ) : Prop := Activo b x ∧ ¬Activo (b+1) x

theorem mayor (a : Sale b x y) : b<y := by
  induction a with
  | fuera h => exact h
  | dentro _ _ ih => exact ih

theorem unico (a : Sale b x y) (r : Sale b x t) : y=t := by
  induction a with
  | fuera h => cases r with
    | fuera _ => rfl
    | dentro _ _ => omega
  | dentro h _ ih => cases r with
    | fuera _ => omega
    | dentro _ q => exact ih q

theorem hasta (a : Sale b x y) :
    ∃ i, iterar i x=y ∧ ∀ j<i, iterar j x≤b := by
  induction a with
  | fuera _ => exact ⟨0,rfl,by intros;omega⟩
  | @dentro x y h _ ih =>
    obtain ⟨i,e,p⟩ := ih
    refine ⟨i+1,e,?_⟩
    intro j a
    cases j with
    | zero => exact h
    | succ j => exact p _ (by omega)

theorem desde (h : ∀ j<i, iterar j x≤b) (a : Sale b (iterar i x) y) : Sale b x y := by
  induction i generalizing x with
  | zero => exact a
  | succ i ih =>
    exact Sale.dentro (h 0 (by omega)) (ih (fun j l=>h (j+1) (by omega)) a)

theorem prolonga (a : Sale b x y) (h : b≤c) (r : Sale c y z) : Sale c x z := by
  obtain ⟨i,e,p⟩ := hasta a
  exact desde (i:=i) (fun j k => (p _ k).trans h) (by rwa [e])

theorem despues (a : Sale b x y) (h : b≤c) (r : Sale c x z) : Sale c y z := by
  induction a with
  | fuera _ => exact r
  | dentro g _ ih => cases r with
    | fuera _ => omega
    | dentro _ w => exact ih w

theorem corta (a : Sale c x y) (h : b≤c) : ∃ z, Sale b x z := by
  induction a with
  | fuera g => exact ⟨_,Sale.fuera (by omega)⟩
  | @dentro x y _ _ ih =>
    by_cases q : x≤b
    · obtain ⟨_,k⟩ := ih
      exact ⟨_,Sale.dentro q k⟩
    exact ⟨_,Sale.fuera (by omega)⟩

theorem anterior (a : Sale b x y) (h : x≤b) : ∃ z, z≤b ∧ T z=y := by
  induction a with
  | fuera g => omega
  | @dentro x y g r ih =>
    by_cases w : T x≤b
    · exact ih w
    exact ⟨x,g,unico (Sale.fuera (by omega)) r⟩

theorem cruza (f : b<iterar i x) : ∃ z, Sale b x z := by
  induction i generalizing x with
  | zero => exact ⟨x,Sale.fuera f⟩
  | succ i ih =>
    by_cases h : x≤b
    · obtain ⟨z,g⟩ := ih (x:=T x) f
      exact ⟨_,Sale.dentro h g⟩
    exact ⟨_,Sale.fuera (by omega)⟩

theorem acota (f : ∀ z, ¬Sale b x z) (i : ℕ) : iterar i x ≤ b := by
  by_contra! h
  obtain ⟨z,g⟩ := cruza h
  exact f z g

theorem lider (hx : 0<x) (p : x≤b) (a : Sale b x y) :
    ∃ z, Lider b y z ∧ z≤x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases e : ∃ z, 0<z ∧ z<x ∧ Sale b z y
    · obtain ⟨z,g,m,r⟩ := e
      obtain ⟨u,w,j⟩ := ih z m g (by omega) r
      exact ⟨u,w,by omega⟩
    exact ⟨x,⟨hx,p,a,fun z m l q=>e ⟨z,m,l,q⟩⟩,le_rfl⟩

theorem dos_lideres (a : Lider b y x) (r : Lider b y z) : x=z := by
  rcases lt_trichotomy x z with h|h|h
  · exact False.elim (r.2.2.2 x a.1 h a.2.2.1)
  · exact h
  exact False.elim (a.2.2.2 z r.1 h r.2.2.1)

theorem activo (a : Activo c x) (p : x≤b) (h : b≤c) : Activo b x := by
  obtain ⟨y,m,_,r,f⟩ := a
  obtain ⟨z,t⟩ := corta r h
  exact ⟨z,m,p,t,fun u k l w=>f u k l (prolonga w h (despues t h r))⟩

theorem nace (p : Admite x) : Activo x x := by
  unfold Admite at p
  have a : x<T x := by unfold T;split <;> omega
  refine ⟨_,by omega,le_rfl,Sale.dentro le_rfl (Sale.fuera a),?_⟩
  intro z _ m r
  obtain ⟨i,e,w⟩ := hasta r
  cases i with
  | zero => change z=T x at e;omega
  | succ i =>
    have u := w i (by omega)
    rw [CodexBVisita.paso] at e
    have g : iterar i z=x := by unfold T at a e;split_ifs at * <;> omega
    cases i with
    | zero => change z=x at g;omega
    | succ j =>
      have l := w j (by omega)
      rw [CodexBVisita.paso] at g
      unfold T at g
      split at g <;> omega

theorem admisible (a : Activo b x) : Admite x := by
  obtain ⟨y,h,k,g,t⟩ := a
  constructor
  · by_contra! p
    cases g with
    | fuera _ => omega
    | dentro _ f => exact t (T x) (by unfold T;split <;> omega) (by unfold T;split <;> omega) f
  · intro j
    let w := (2*x-1)/3
    have p : 0<w := by unfold w;omega
    have l : w<x := by unfold w;omega
    have e : T w=x := by unfold w T;split <;> omega
    exact t _ p l (Sale.dentro (by omega) (by rwa [e]))

theorem una_vez (a : SaleDeLista b x) (k : SaleDeLista c x) : b=c := by
  obtain ⟨_,_,p,_⟩ := a.1
  obtain ⟨_,_,q,_⟩ := k.1
  rcases lt_trichotomy b c with h|h|h
  · exact False.elim (a.2 (activo k.1 (by omega) h))
  · exact h
  exact False.elim (k.2 (activo a.1 (by omega) h))

end CodexBPrimerExceso

#print axioms CodexBPrimerExceso.unico
#print axioms CodexBPrimerExceso.lider
#print axioms CodexBPrimerExceso.activo
#print axioms CodexBPrimerExceso.nace
#print axioms CodexBPrimerExceso.admisible
#print axioms CodexBPrimerExceso.una_vez
