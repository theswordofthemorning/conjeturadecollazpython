/- Las tres posibilidades se transmiten a cada traza, aunque las
   elecciones de hoja cambien cada vez y no haya un selector fijo. -/
import CaminoTerminal
import RedSinPlazo
namespace CaminoTerminal
open Salidas Copa VecinasPrefijo TerminalesHuella FuenteTerminal ComponenteTerminal
open ParesRelativos TrasladoBajadas

def Doble (f : Nat → Nat) := ∃ i j, i<j ∧ f i=f j
def Escapa (f : Nat → Nat) := ∀ n, ∃ i, ∀ j, i≤j → n≤f j
def Acotadas (x : Nat) := ∃ M, ∀ t, Terminal t → Alcanza x t → t≤M
variable {x n s t i j : Nat} {f : Nat → Nat}

theorem finita (r : Repite x) : ∃ M, ∀ i, iterar i x≤M := by
  obtain ⟨a,b,h,p⟩ := r
  obtain ⟨M,w⟩ := RedSinPlazo.techo x b
  refine ⟨M,?_⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases q : i≤b
    · exact w i q
    have z : iterar i x=iterar (a+(i-b)) x := by
      conv => lhs; rw [show i=b+(i-b) by omega,sumar,← p]
      rw [sumar]
    rw [z]
    exact ih _ (by omega)

theorem agotar (h : ¬Doble f) : Escapa f := by
  intro n
  induction n with
  | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨b,w⟩ := ih
    by_cases e : ∃ i, b≤i ∧ f i=n
    · obtain ⟨i,k,r⟩ := e
      refine ⟨i+1,fun j u => ?_⟩
      have a := w j (by omega)
      have d : f i≠f j := fun v => h ⟨i,j,by omega,v⟩
      omega
    refine ⟨b,fun j u => ?_⟩
    have := w j u
    have d : f j≠n := fun v => e ⟨j,u,v⟩
    omega

theorem acotadas (p : 0<x) (r : Repite x) : Acotadas x := by
  obtain ⟨M,h⟩ := finita r
  refine ⟨M,?_⟩
  rintro t _ ⟨i,g⟩
  exact Nat.le_trans (RelojFuente.limite (positivo p i) g) (h i)

theorem doble (g : 0<x) (p : Traza x f) (u : Acotadas x) : Doble f := by
  obtain ⟨M,h⟩ := u
  apply Classical.byContradiction
  intro r
  obtain ⟨i,q⟩ := agotar r (M+1)
  have := q i (Nat.le_refl _)
  have := h _ (terminal p i) (desde g p i)
  omega

theorem coincide (g : 0<x) (p : Traza x f) : Repite x ↔ Doble f := by
  constructor
  · exact fun h => doble g p (acotadas g h)
  rintro ⟨i,j,l,q⟩
  exact repite p l q

theorem equivalencia (g : 0<x) : Repite x ↔ Acotadas x :=
  ⟨acotadas g,fun u => (coincide g (existe SumideroTerminal.selector g)).mpr
    (doble g (existe SumideroTerminal.selector g) u)⟩

theorem infinita (g : 0<x) (p : Traza x f) : ¬Repite x ↔ Escapa f := by
  constructor
  · exact fun h => agotar (fun u => h ((coincide g p).mpr u))
  intro r v
  obtain ⟨M,w⟩ := acotadas g v
  obtain ⟨i,q⟩ := r (M+1)
  have := q i (Nat.le_refl _)
  have := w _ (terminal p i) (desde g p i)
  omega

theorem llegada (p : Traza x f) : Llega x ↔ ∃ i, f i=1 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro w
    have z : ∀ i, Llega (f i) ∧ i+ParesTerminales.E (f i)≤ParesTerminales.E x := by
      intro i
      induction i with
      | zero => simpa using ParesTerminales.cadena h p.1.1
      | succ i ih =>
        rcases p.2 i with ⟨q,_⟩|⟨n,u,v⟩
        · exact False.elim (w ⟨_,q⟩)
        obtain ⟨g,d⟩ := ParesTerminales.disminuye ih.1 u v
        exact ⟨g,by omega⟩
    have := (z (ParesTerminales.E x+1)).2
    omega
  rintro ⟨i,q⟩
  obtain ⟨m,n,w,_⟩ := prefijo p i
  rw [q] at w
  exact (mismo_fin (show Junta x 1 from ⟨_,_,w⟩)).mpr ⟨0,rfl⟩

end CaminoTerminal
#print axioms CaminoTerminal.coincide
#print axioms CaminoTerminal.equivalencia
#print axioms CaminoTerminal.infinita
#print axioms CaminoTerminal.llegada
