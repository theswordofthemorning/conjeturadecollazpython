/- Orientar D hacia abajo y R hacia arriba en la parte superior del techo. -/
import RangoPrecio
namespace AristasMitad
open VecinasPrefijo TechoTerminal MinimosTecho

def Paso (M x y : Nat) :=
  0<x ∧ x≤M ∧ y≤M ∧ ((1<x ∧ x%4=1 ∧ 4*y=3*x+1) ∨ 3*x+1=2*y)

def Vivo (M x : Nat) :=
  M<2*x ∧ x≤M ∧ x%2=1 ∧ (∃ F, FinImpar x F ∧ F%4=3) ∧
  (x%4=1 → 2*M<3*x+1)

def Escapa (M x : Nat) := ∃ y, Red M x y ∧ 2*y≤M

variable {M x y z F : Nat}

theorem red (p : Paso M x y) : Red M x y := by
  obtain ⟨a,b,c,h|h⟩ := p
  · exact .baja a b (Or.inr (Or.inl h))
  · exact .vuelta (.baja (by omega) c (Or.inr (Or.inr (Or.inl ⟨by omega,h⟩))))

theorem entrada (p : Paso M x z) (q : Paso M y z) : x=y := by
  unfold Paso at *
  omega

theorem salida (v : Vivo M x) (p : Paso M x y) (q : Paso M x z) : y=z := by
  unfold Vivo at v
  unfold Paso at *
  omega

theorem sano (u : 2≤M) (a : 0<x) (b : x≤M) (g : ¬Escapa M x) : Vivo M x := by
  have e : M<2*x := Nat.lt_of_not_ge (fun h => g ⟨x,.base a b,h⟩)
  have w : ¬Baja x (x/2) := fun h => g ⟨_,.baja a b h,by omega⟩
  have o : x%2=1 := by
    apply Classical.byContradiction
    intro h
    exact w (Or.inl ⟨by omega,rfl⟩)
  obtain ⟨F,d,j⟩ := VecinasPrefijo.existe x
  have r : F%4=3 := by
    apply Classical.byContradiction
    intro h
    exact w (Or.inr (Or.inr (Or.inr ⟨by omega,o,rfl,F,d,by omega⟩)))
  refine ⟨e,b,o,⟨F,d,r⟩,fun h => Nat.lt_of_not_ge fun l => ?_⟩
  exact g ⟨(3*x+1)/4,.baja a b (Or.inr (Or.inl ⟨by omega,h,by omega⟩)),by omega⟩

theorem vecina (v : Vivo M x) (h : (Baja x y ∨ (y≤M ∧ Baja y x))) :
    Paso M x y ∨ Paso M y x := by
  obtain ⟨a,b,o,⟨F,d,j⟩,_⟩ := v
  rcases h with h|⟨t,h⟩
  · rcases h with h|h|h|⟨_,_,_,G,f,g⟩
    · omega
    · exact Or.inl ⟨by omega,b,by omega,Or.inl h⟩
    · exact Or.inr ⟨by omega,by omega,b,Or.inr h.2⟩
    have := TerminalesHuella.unico d f
    omega
  rcases h with h|h|h|h
  · omega
  · exact Or.inr ⟨by omega,t,b,Or.inl h⟩
  · exact Or.inl ⟨by omega,b,t,Or.inr h.2⟩
  · omega

theorem inicio (n : Nat) : ¬Paso (24*n+16) x (18*n+13) := by
  unfold Paso
  omega

theorem fin (n : Nat) : ¬Paso (24*n+16) (16*n+11) x := by
  unfold Paso
  omega

end AristasMitad
#print axioms AristasMitad.red
#print axioms AristasMitad.entrada
#print axioms AristasMitad.salida
#print axioms AristasMitad.sano
#print axioms AristasMitad.vecina
#print axioms AristasMitad.inicio
#print axioms AristasMitad.fin
