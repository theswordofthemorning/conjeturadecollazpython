import CodexBDetectaHoja

/- Codex B · Dos preguntas que se pueden contestar para una sola
   hoja alargando su trayectoria y las de las hojas menores. -/
namespace CodexBFiltroHoja
open Salidas Finset CodexBCancelarV CodexBHojaV CodexBReglasHojas
open CodexBReglaV CodexBEntrada CodexBEmpaque CodexBSincronia
open IgualdadIdentitaria CodexBIdentidad
variable {s : Finset ℕ} {x y i j d k : ℕ}

def Temprana (d x : ℕ) :=
  Hoja x ∧ 2< iterar d x ∧ ∀ y<x, Hoja y → iterar d x≠iterar d y

def Sola (d x : ℕ) :=
  Hoja x ∧ 2< iterar d x ∧ ∀ y≤x, Hoja y → ∀ i≤d, ∀ j≤d,
    iterar i x=iterar j y → x=y ∧ i=j

instance (d x : ℕ) : Decidable (Temprana d x) := by unfold Temprana;infer_instance
instance (d x : ℕ) : Decidable (Sola d x) := by  
  unfold Sola
  haveI (y i : ℕ) : Decidable (∀ j≤d, iterar i x=iterar j y → x=y ∧ i=j) := by
    simp only [←Nat.lt_succ_iff];infer_instance
  haveI (y : ℕ) : Decidable (∀ i≤d, ∀ j≤d, iterar i x=iterar j y → x=y ∧ i=j) := by
    apply decidable_of_iff (∀ i<d+1, ∀ j≤d, iterar i x=iterar j y → x=y ∧ i=j)
    simp only [Nat.lt_succ_iff]
  apply decidable_of_iff (Hoja x ∧ 2< iterar d x ∧ ∀ y<x+1, Hoja y →
    ∀ i≤d, ∀ j≤d, iterar i x=iterar j y → x=y ∧ i=j)
  simp only [Nat.lt_succ_iff]

theorem antes (p : Temprana d x) (l : k≤d) : Temprana k x :=
  ⟨p.1,CodexBReglasHojas.atras p.2.1 l,fun y g h e=>p.2.2 y g h (posterior e l)⟩

theorem bajo (p : Sola d x) (l : k≤d) : Sola k x :=
  ⟨p.1,CodexBReglasHojas.atras p.2.1 l,
    fun y t q i a j b=>p.2.2 y t q i (a.trans l) j (b.trans l)⟩

theorem implica (p : Sola d x) : Temprana d x :=
  ⟨p.1,p.2.1,fun y t q e=>t.ne (p.2.2 y t.le q _ le_rfl _ le_rfl e).1.symm⟩

theorem reloj (p : Temprana d x) (q : Temprana d y)
    (h : iterar d x=iterar d y) : x=y := by
  rcases lt_trichotomy x y with l|l|l
  · exact absurd h.symm (q.2.2 _ l p.1)
  · exact l
  exact absurd h (p.2.2 _ l q.1)

theorem completa (f : ∀ x∈s, Sola d x) : Activas Cancela d s := by
  refine ⟨(equiv (fun x h=>(f x h).1)).mpr ?_,fun x h=>⟨(f x h).1,(f x h).2.1⟩⟩
  intro x h y g i l j m e
  rcases le_total y x with t|t
  · exact (f x h).2.2 y t (f y g).1 i l j m e
  obtain ⟨r,u⟩ := (f y g).2.2 x t (f x h).1 j m i l e.symm
  exact ⟨r.symm,u.symm⟩

def Primera (x : ℕ) :=
  Hoja x ∧ ¬Identicos x 1 ∧ ∀ y, Hoja y → Coinciden x y → x≤y

def Minima (x : ℕ) :=
  Hoja x ∧ ¬Repite x ∧ ∀ y, Hoja y → Identicos x y → x≤y

theorem positiva (p : Hoja x) : 0<x := by unfold Hoja at p;omega

theorem todas : (∀ d, Temprana d x) ↔ Primera x := by
  constructor
  · intro p
    refine ⟨(p 0).1,(fuera (positiva (p 0).1)).mpr (fun d=>(p d).2.1),?_⟩
    rintro y t ⟨i,e⟩
    exact le_of_not_gt (fun l=>(p i).2.2 y l t e)
  rintro ⟨h,g,f⟩ d
  exact ⟨h,(fuera (positiva h)).mp g d,fun y l p e=>l.not_ge (f y p ⟨d,e⟩)⟩

theorem unica : (∀ d, Sola d x) ↔ Minima x := by
  constructor
  · intro f
    have h : Hoja x := (f 0).1
    refine ⟨h,fuga.mpr ?_,?_⟩
    · intro i j e
      exact ((f (max i j)).2.2 x le_rfl h i (le_max_left _ _) j (le_max_right _ _) e).2
    intro y g t
    obtain ⟨i,j,e⟩ := (shortcut _ _).mp t
    by_contra! l
    exact l.ne ((f (max i j)).2.2 y l.le g i (le_max_left _ _) j (le_max_right _ _) e).1.symm
  rintro ⟨p,t,g⟩ d
  have r : ¬Identicos x 1 := fun e=>t ((clase e).mpr ⟨0,CodexBCancelarTotal.uno⟩)
  refine ⟨p,(fuera (positiva p)).mp r d,?_⟩
  intro y a h i _ j _ e
  obtain rfl := le_antisymm a (g _ h ((shortcut _ _).mpr ⟨i,j,e⟩))
  exact ⟨rfl,fuga.mp t e⟩

end CodexBFiltroHoja

#print axioms CodexBFiltroHoja.completa
#print axioms CodexBFiltroHoja.todas
#print axioms CodexBFiltroHoja.unica

