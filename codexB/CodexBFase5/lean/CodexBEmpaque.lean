import CodexBIgualdadV

/- Codex B · Sobre hojas las rutas hasta el plazo son simples y
   disjuntas exactamente cuando evitan las dos ramas de cada V. -/
namespace CodexBEmpaque
open Salidas Finset CodexBReglaV CodexBCancelarV CodexBHojaV CodexBReglasHojas
variable {s : Finset ℕ} {x y z i j d n : ℕ}

def Separadas (d : ℕ) (s : Finset ℕ) :=
  ∀ x∈s, ∀ y∈s, ∀ i≤d, ∀ j≤d, iterar i x=iterar j y → x=y ∧ i=j

def tramo (d x : ℕ) := (range (d+1)).image (fun i=>iterar i x)

theorem pasa : z∈tramo d x ↔ ∃ i≤d, iterar i x=z := by
  simp only [tramo,mem_image,mem_range,Nat.lt_succ_iff]

theorem antes (f : Cancela d s) (a : x∈s) (b : y∈s) (p : Hoja x) (q : Hoja y)
    (l : i≤j) (t : j≤d) (e : iterar i x=iterar j y) : x=y ∧ i=j := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  have u := unica q p (f x a y b _ _ t e).symm
  exact ⟨u.2.symm,by rw [u.1,Nat.add_zero]⟩

theorem equiv (h : ∀ x∈s, Hoja x) : Cancela d s ↔ Separadas d s := by
  constructor
  · intro f x a y b i l j t e
    rcases le_total i j with g|g
    · exact antes f a b (h x a) (h y b) g t e
    obtain ⟨p,q⟩ := antes f b a (h y b) (h x a) g l e.symm
    exact ⟨p.symm,q.symm⟩
  intro f x a y b i j l e
  obtain ⟨rfl,u⟩ := f x a y b i (by omega) _ l e
  rw [show j=0 by omega]
  rfl

theorem sitios (g : Separadas d s) (a : x∈s) (b : y∈s)
    (p : z∈tramo d x) (q : z∈tramo d y) : x=y := by
  obtain ⟨i,l,e⟩ := pasa.mp p
  obtain ⟨j,t,v⟩ := pasa.mp q
  exact (g x a y b i l j t (e.trans v.symm)).1

theorem simple (g : Separadas d s) (a : x∈s) : (tramo d x).card=d+1 := by
  rw [tramo,card_image_of_injOn,card_range]
  exact fun i l j t e=>(g x a x a _ (Nat.le_of_lt_succ (mem_range.mp l))
    _ (Nat.le_of_lt_succ (mem_range.mp t)) e).2

theorem uves_y_tramos (h : ∀ x∈s, Hoja x) : SinV d s ↔ Separadas d s :=
  (uves d s).symm.trans (equiv h)

end CodexBEmpaque

#print axioms CodexBEmpaque.uves_y_tramos
#print axioms CodexBEmpaque.sitios
#print axioms CodexBEmpaque.simple

