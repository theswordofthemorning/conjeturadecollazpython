import CodexBMenorContraejemplo

/- Codex B · Dos orígenes se reúnen bajo techo si caben las dos
   rutas hasta la cita, incluyendo sus extremos y la fecha cero. -/
namespace CodexBComponente
open Salidas CodexBPrimerExceso CodexBPotencialCaja CodexBIdentidad IgualdadIdentitaria
variable {b c x y z w v d i j : ℕ}

def Ruta (b x y : ℕ) := ∃ i, iterar i x=y ∧ Dentro b i x
def Une (b x y : ℕ) := ∃ z, Ruta b x z ∧ Ruta b y z
def Libre (b x : ℕ) := 0<x ∧ x≤b ∧ ∀ y, 0<y → y<x → ¬Une b x y
def Pierde (b x : ℕ) := Libre b x ∧ ¬Libre (b+1) x

theorem cero (h : x≤b) : Ruta b x x :=
  ⟨0,rfl,fun i u=>by rw [show i=0 by omega,iterar];exact h⟩

theorem Ruta.lados (g : Ruta b x y) : x≤b ∧ y≤b := by
  obtain ⟨i,e,q⟩ := g
  exact ⟨q 0 (Nat.zero_le _),e ▸ q i le_rfl⟩

theorem Ruta.abre (g : Ruta b x y) (v : b≤c) : Ruta c x y := by
  obtain ⟨i,e,q⟩ := g
  exact ⟨i,e,fun j h=>(q j h).trans v⟩

theorem Ruta.paso (h : x≤b) (g : Ruta b (T x) y) : Ruta b x y := by
  obtain ⟨i,e,q⟩ := g
  refine ⟨i+1,e,?_⟩
  rintro (_|k) r
  · exact h
  exact q k (by omega)

theorem Ruta.trans (g : Ruta b x y) (h : Ruta b y z) : Ruta b x z := by
  obtain ⟨i,r,p⟩ := g
  obtain ⟨j,e,q⟩ := h
  refine ⟨i+j,by rw [sumar,r,e],?_⟩
  intro k l
  rcases le_total k i with v|v
  · exact p _ v
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le v
  rw [sumar,r]
  exact q a (by omega)

theorem cola (h : Dentro b j x) (g : iterar j x=y) (l : i≤j) :
    Ruta b (iterar i x) y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨k,by rw [←sumar,g],fun d m=>by rw [←sumar];exact h _ (by omega)⟩

theorem Ruta.orden (g : Ruta b x y) (h : Ruta b x z) :
    Ruta b y z ∨ Ruta b z y := by
  obtain ⟨i,rfl,p⟩ := g
  obtain ⟨j,rfl,q⟩ := h
  rcases le_total i j with l|l
  · exact .inl (cola q rfl l)
  exact .inr (cola p rfl l)

theorem Ruta.une (g : Ruta b x y) : Une b x y := ⟨_,g,cero g.lados.2⟩

theorem Une.refl (h : x≤b) : Une b x x := (cero h).une

theorem Une.lados (h : Une b x y) : x≤b ∧ y≤b := by
  obtain ⟨_,r,s⟩ := h
  exact ⟨r.lados.1,s.lados.1⟩

theorem Une.abre (h : Une b x y) (u : b≤c) : Une c x y := by
  obtain ⟨_,r,s⟩ := h
  exact ⟨_,r.abre u,s.abre u⟩

theorem Une.sim (h : Une b x y) : Une b y x := by
  obtain ⟨_,r,s⟩ := h
  exact ⟨_,s,r⟩

theorem Une.trans (h : Une b x y) (g : Une b y z) : Une b x z := by
  obtain ⟨a,r,s⟩ := h
  obtain ⟨c,y',u⟩ := g
  rcases s.orden y' with l|l
  · exact ⟨_,r.trans l,u⟩
  exact ⟨_,r,u.trans l⟩

theorem Une.clase (h : Une b x y) : Identicos x y := by
  obtain ⟨_,⟨i,q,_⟩,⟨j,e,_⟩⟩ := h
  exact (shortcut _ _).mpr ⟨i,j,q.trans e.symm⟩

theorem ruta (x i : ℕ) : Ruta (2^i*x) x (iterar i x) :=
  ⟨i,rfl,CodexBPrimeraAcotada.altura (le_refl (2^i)) (le_refl x)⟩

theorem clase (h : Identicos x y) : ∃ b, Une b x y := by
  obtain ⟨i,j,e⟩ := (shortcut _ _).mp h
  exact ⟨2^i*x+2^j*y,_,(ruta x i).abre (by omega),by rw [e];exact (ruta y j).abre (by omega)⟩

theorem Libre.desciende (h : Libre c x) (l : x≤b) (q : b≤c) : Libre b x :=
  ⟨h.1,l,fun _ p u w=>h.2.2 _ p u (w.abre q)⟩

theorem una (a : Pierde b x) (d : Pierde c x) : b=c := by
  rcases lt_trichotomy b c with l|l|l
  · exact (a.2 (d.1.desciende (a.1.2.1.trans (Nat.le_succ _)) l)).elim
  · exact l
  exact (d.2 (a.1.desciende (d.1.2.1.trans (Nat.le_succ _)) l)).elim

end CodexBComponente

#print axioms CodexBComponente.Une.trans
#print axioms CodexBComponente.clase
#print axioms CodexBComponente.una
