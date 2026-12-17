/- El primer evento detecta exactamente la componente de una
   fuente cerrada, aun si se admiten ciclos ajenos al 1. -/
import PrimeraMarca
namespace DetectorTecho
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal TechoTerminal MinimosTecho
open FronteraTecho PersistenciaTecho CierreTecho MaximoCiclo PrimeraMarca
variable {M x n k s : Nat}

theorem unicoEvento (p : Primera M x n) (q : Primera M x k) : n=k := by
  obtain ⟨i,a,h⟩ := p
  obtain ⟨j,b,g⟩ := q
  rcases Nat.lt_trichotomy i j with v|v|v
  · exact False.elim (g i v n a)
  · subst j
    have := a.2
    have := b.2
    omega
  exact False.elim (h j v k b)

theorem directa (f : Fuente n s) (b : M<24*n+17) (r : Red M x s) :
    Primera M x n := by
  rw [PrimeraMarca.conserva r,racha (valor f).1,inicio]
  exact Or.inl (formas.mpr ⟨b,Or.inl (by omega)⟩)

theorem sinUno (p : Primera M x n) (r : Red M x 1) : False := by
  obtain ⟨i,e,_⟩ := (PrimeraMarca.conserva r).mp p
  have h (j : Nat) : iterar j 1=1 ∨ iterar j 1=2 := by
    induction j with
    | zero => exact Or.inl rfl
    | succ j ih =>
      rw [sumar j 1]
      rcases ih with v|v <;> rw [v] <;> decide
  have := h i
  have := formas.mp e
  omega

theorem minimo (p : Primera M x n) (r : Red M x y) :
    ∃ m, Red M x m ∧ Minimo M m := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases g : ∃ z, Red M y z ∧ z<y
    · obtain ⟨z,t,v⟩ := g
      exact ih _ v (.unir r t)
    have a := limites r
    have v : y≠1 := by
      intro b
      subst y
      exact sinUno p r
    exact ⟨y,r,by omega,by omega,fun z h => Nat.le_of_not_lt (fun e => g ⟨z,h,e⟩)⟩

theorem ninguna (p : Primera M x n) (r : Red M x m) (u : Exceso M m) : False := by
  obtain ⟨k,b,c,t⟩ := indiceDe u
  obtain ⟨i,e,_⟩ := (PrimeraMarca.conserva (Red.unir r t)).mp p
  have h := e.1
  have v : iterar (i+2) (18*k+13)=27*n+20 := by rw [sumar]; exact e.2
  rw [show i+2=1+(i+1) by omega,sumar 1,show iterar 1 (18*k+13)=_ from paso k] at v
  have := mayor c (i+1) n v
  omega

theorem exacto (a : 0<x) (b : x≤M) :
    Primera M x n ↔ M<24*n+17 ∧ ∃ s, Fuente n s ∧ Red M x s := by
  constructor
  · intro p
    obtain ⟨m,r,h⟩ := minimo p (.base a b)
    have w : ConFuente M m := Classical.byContradiction fun g => ninguna p r ⟨h,g⟩
    obtain ⟨s,t,k,f,o⟩ := w
    have l := Red.unir r t
    have := unicoEvento p (directa f o l)
    subst k
    exact ⟨o,s,f,l⟩
  rintro ⟨v,s,f,r⟩
  exact directa f v r

end DetectorTecho
#print axioms DetectorTecho.unicoEvento
#print axioms DetectorTecho.directa
#print axioms DetectorTecho.ninguna
#print axioms DetectorTecho.exacto
