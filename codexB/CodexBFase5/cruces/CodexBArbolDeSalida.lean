import CodexBCortePorPadre

/- Codex B · Certificado finito de todos los antecesores del
   primer corte a lo largo de una progresión. Cada bifurcación
   conserva las dos posibilidades reales cuando ambas existen. -/
namespace CodexBArbolDeSalida
open Salidas (T iterar sumar)
open CodexBRedPorPrimerCorte
open CodexBEnsayoDeCorte (permite)
open CodexBTablaDeCortes (marca)
attribute [local irreducible] T iterar marca
variable {x u z v y i d n : ℕ}

def arbol : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,_ => false
  | d+1,x,u,z,v =>
    decide (x≤z ∧ u≤v ∧ v%2187=0) &&
    (if marca ((2*z)%2187) then arbol d x u (2*z) (2*v) else true) &&
    (if z%3=2 then arbol d x u ((2*z-1)/3) (2*(v/3)) else true)

theorem desarma (h : alcanza permite y z) :
    y=z ∨ ∃ w, alcanza permite y w ∧ permite w ∧ T w=z := by
  obtain ⟨i,a,rfl⟩ := h
  cases i with
  | zero => left;rw [iterar]
  | succ i =>
    refine Or.inr ⟨iterar i y,⟨i,quedan a (by omega),rfl⟩,a _ (by omega),?_⟩
    rw [sumar,iterar,iterar]

theorem par (a : y%2=0) (h : T y=z+v*n) (p : permite y) (b : v%2187=0) :
    marca ((2*z)%2187)=true ∧ y=2*z+2*v*n := by
  rw [T,ite_eq_left a] at h
  have t : y=2*z+2*v*n := by rw [mul_assoc];omega
  refine ⟨?_,t⟩
  have f := p.resolve_left (by omega)
  obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero b
  rwa [t,show 2*(2187*k)*n=2187*(2*k*n) by ring,Nat.add_mul_mod_self_left] at f

theorem impar (a : y%2≠0) (h : T y=z+v*n) (b : v%2187=0) :
    z%3=2 ∧ y=(2*z-1)/3+2*(v/3)*n := by
  rw [T,ite_eq_right a] at h
  have w : 3∣v := dvd_trans (by decide : 3∣2187) (Nat.dvd_of_mod_eq_zero b)
  obtain ⟨k,rfl⟩ := w
  rw [mul_assoc] at h
  rw [Nat.mul_div_cancel_left _ (by decide),mul_assoc]
  omega

theorem exhaustivo (a : arbol d x u z v=true) (g : alcanza permite y (z+v*n)) :
    x+u*n≤y := by
  induction d generalizing z v with
  | zero => simp [arbol] at a
  | succ d ih =>
    rw [arbol,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at a
    obtain ⟨⟨⟨h,l,t⟩,e⟩,f⟩ := a
    rcases desarma g with rfl|⟨w,p,k,j⟩
    · exact Nat.add_le_add h (Nat.mul_le_mul_right _ l)
    by_cases i : w%2=0
    · obtain ⟨b,rfl⟩ := par i j k t
      rw [ite_eq_left b] at e
      exact ih e p
    obtain ⟨b,rfl⟩ := impar i j t
    rw [ite_eq_left b] at f
    exact ih f p

theorem certifica (a : arbol d x u z v=true) (g : salida permite (x+u*n) (z+v*n)) :
    minima permite (x+u*n) := by
  rw [minimo g]
  exact fun _ _ e=>exhaustivo a e.1

end CodexBArbolDeSalida
#print axioms CodexBArbolDeSalida.desarma
#print axioms CodexBArbolDeSalida.exhaustivo
#print axioms CodexBArbolDeSalida.certifica
