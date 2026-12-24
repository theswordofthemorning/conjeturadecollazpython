import CodexBAvocetasExtremoOpuesto

/- Codex B · R677 · Avocetas. Para un paso que sea potencia de tres al menos nueve, la ventana de cuatro pasos sólo ve las dos unidades extremas y sólo con exponente par. -/
namespace CodexBAvocetasVentanaDeCuatro
open Salidas (iterar)
open Reinicios (alzar peso)
open CodexBAvocetasExtremoOpuesto (alternativas)
open CodexBAvocetasOchoRestos (completo alterna)
open CodexBAvocetasCopias (puntas)
open CodexBPendientesImpares (Cita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {i j v z w : ℕ}

theorem primero (t : ℕ) : iterar 2 (2+12*t)=iterar 4 (3+16*t) := by
  rw [show 2+12*t=2+2^2*(3*t) by ring,show 3+16*t=3+2^4*t by ring,
    (alzar ..).1,(alzar ..).1,show iterar 2 2=2 by decide +kernel,
    show iterar 4 3=2 by decide +kernel,show peso 2 2=1 by decide +kernel,
    show peso 4 3=2 by decide +kernel]
  ring

theorem tercero (t : ℕ) : iterar 2 (8+12*t)≠iterar 4 (11+16*t) := by
  rw [show 8+12*t=8+2^2*(3*t) by ring,show 11+16*t=11+2^4*t by ring,
    (alzar ..).1,(alzar ..).1,show iterar 2 8=2 by decide +kernel,
    show iterar 4 11=20 by decide +kernel,show peso 2 8=0 by decide +kernel,
    show peso 4 11=3 by decide +kernel]
  omega

theorem atras (h : z+1=v) (r : v%8=1 ∨ v%8=3) :
    iterar 2 (z+2*v)=iterar 4 (z+3*v) ↔ v%8=1 := by
  rcases r with t|t
  · rw [show z+2*v=2+12*(v/4) by omega,show z+3*v=3+16*(v/4) by omega]
    exact iff_of_true (primero _) t
  rw [show z+2*v=8+12*(v/4) by omega,show z+3*v=11+16*(v/4) by omega]
  exact iff_of_false (tercero _) (by omega)

theorem extremos (l : i≤4) (t : j≤4) (q : i=4 ∨ j=4)
    (a : 0<z) (h : z<v) (b : 9≤v) (r : v%8=1 ∨ v%8=3)
    (g : iterar i (z+2*v)=iterar j (z+3*v)) :
    (z=1 ∨ z+1=v) ∧ v%8=1 := by
  rcases alternativas l t q a h b g with ⟨e,f⟩|⟨e,f,m⟩
  · subst i j
    have u := (completo a (by omega : 0<v)).mp g
    exact ⟨Or.inl u.1,u.2⟩
  subst i j
  exact ⟨Or.inr m,(atras m r).mp g⟩

theorem clasifica (a : 0<z) (h : z<v) (b : 9≤v) (r : v%8=1 ∨ v%8=3) :
    Cita 4 (z+2*v) (z+3*v) ↔ (z=1 ∨ z+1=v) ∧ v%8=1 := by
  constructor
  · rw [puntas]
    rintro (⟨i,l,g⟩|⟨j,t,g⟩)
    · exact extremos l le_rfl (Or.inr rfl) a h b r g
    exact extremos le_rfl t (Or.inl rfl) a h b r g.symm
  rintro ⟨f|f,u⟩
  · exact ⟨4,le_rfl,3,by decide,(completo a (by omega)).mpr ⟨f,u⟩⟩
  exact ⟨2,by decide,4,le_rfl,(atras f r).mpr u⟩

theorem potencias (a : 0<z) (h : z<3^w) (u : 2≤w) :
    Cita 4 (z+2*3^w) (z+3*3^w) ↔ (z=1 ∨ z+1=3^w) ∧ w%2=0 := by
  have b : 9≤3^w := Nat.pow_le_pow_right (n:=3) (i:=2) (by decide) u
  rw [clasifica a h b (by rw [alterna];omega),alterna]
  omega

end CodexBAvocetasVentanaDeCuatro
#print axioms CodexBAvocetasVentanaDeCuatro.primero
#print axioms CodexBAvocetasVentanaDeCuatro.tercero
#print axioms CodexBAvocetasVentanaDeCuatro.atras
#print axioms CodexBAvocetasVentanaDeCuatro.extremos
#print axioms CodexBAvocetasVentanaDeCuatro.clasifica
#print axioms CodexBAvocetasVentanaDeCuatro.potencias
