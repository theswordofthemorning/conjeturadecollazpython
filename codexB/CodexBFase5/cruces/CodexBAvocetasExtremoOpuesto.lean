import CodexBAvocetasDosRazones

/- Codex B · R676 · Avocetas. Una reunión en los relojes segundo y cuarto sólo puede venir de una unidad antes del extremo opuesto. -/
namespace CodexBAvocetasExtremoOpuesto
open Salidas (iterar)
open Reinicios (peso)
open CodexBAvocetasDosRazones
open CodexBAvocetasDetector (cuatro)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {i j z v : ℕ}

set_option synthInstance.maxSize 4096 in
theorem tabla : ∀ i<5, ∀ j<5, ∀ a<5, ∀ b<5, (i=4 ∨ j=4) →
    6*factor j b<5*factor i a → 16*factor i a<27*factor j b →
    (i=4 ∧ j=3) ∨ (i=2 ∧ j=4 ∧ b=a+1) := by decide +kernel

theorem borde (g : iterar 2 (z+2*v)=iterar 4 (z+3*v))
    (w : peso 4 (z+3*v)=peso 2 (z+2*v)+1) (h : z<v) : z+1=v := by
  let x := z+2*v
  let y := z+3*v
  have t : 3^peso 4 y*(3*y+1)≤3*(2^4*iterar 4 y) := (cuatro y).2 (by unfold y;omega)
  have u : 3*(2^2*iterar 2 x)≤3^peso 2 x*(3*x+2) := (dos x).1
  have f : iterar 2 x=iterar 4 y := g
  have a : peso 4 y=peso 2 x+1 := w
  rw [a,pow_succ,←f] at t
  have b : 3^peso 2 x*(3*(3*y+1))≤3^peso 2 x*(4*(3*x+2)) := by
    rw [←mul_assoc]
    apply t.trans
    convert Nat.mul_le_mul_left 4 u using 1 <;> ring
  have c := Nat.le_of_mul_le_mul_left b (by positivity)
  unfold x y at c
  omega

theorem alternativas (l : i≤4) (r : j≤4) (q : i=4 ∨ j=4)
    (a : 0<z) (h : z<v) (b : 9≤v) (g : iterar i (z+2*v)=iterar j (z+3*v)) :
    (i=4 ∧ j=3) ∨ (i=2 ∧ j=4 ∧ z+1=v) := by
  obtain ⟨u,t⟩ := razones l r a h b g
  rcases tabla i (by omega) j (by omega) _ (Nat.lt_succ_of_le ((pocos i _).trans l)) _
    (Nat.lt_succ_of_le ((pocos j _).trans r)) q u t with e|⟨f,k,w⟩
  · exact Or.inl e
  subst i j
  exact Or.inr ⟨rfl,rfl,borde g w h⟩

end CodexBAvocetasExtremoOpuesto
#print axioms CodexBAvocetasExtremoOpuesto.tabla
#print axioms CodexBAvocetasExtremoOpuesto.borde
#print axioms CodexBAvocetasExtremoOpuesto.alternativas
