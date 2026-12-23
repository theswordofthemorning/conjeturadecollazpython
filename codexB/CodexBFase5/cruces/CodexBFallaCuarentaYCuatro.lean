import CodexBPuntoCuarentaYCuatro

/- Codex B · El fallo de 44 es de conectividad, incluso con un
   número arbitrario de enlaces. Los dos viajeros sí llegan a uno. -/
namespace CodexBFallaCuarentaYCuatro
open Salidas (T iterar sumar)
open CodexBEncuentroDieciseis (viajero)
open CodexBRedDePlazo (grupo toca evita sin)
open CodexBFiltroCuarentaYCuatro (z)
open CodexBPuntoCuarentaYCuatro (no_antes)
open CodexBUmbralDeVentanas (completa abarca unica)
open CodexBVentanaPorCortes (misma aumenta)
open IgualdadIdentitaria (Identicos)
set_option maxRecDepth 40000
set_option maxHeartbeats 30000000
def x : ℕ := 1889806600921947
def y : ℕ := 5536542779631

theorem p : viajero x := by unfold viajero;decide +kernel
theorem q : viajero y := by unfold viajero;decide +kernel
theorem llega : iterar 44 x=z := by decide +kernel
theorem convergen : iterar 219 x=1 ∧ iterar 209 y=1 := by decide +kernel
theorem enlaza : toca 45 x y := by
  exact ⟨p,q,45,le_rfl,35,by decide,by decide +kernel⟩

theorem iguales : Identicos x y :=
  misma (D:=45) (Relation.EqvGen.rel _ _ enlaza)

theorem nunca (j : ℕ) : iterar j y≠z := by
  rcases le_total j 209 with l|l
  · exact sin (by decide +kernel : evita 209 y z=true) l
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  rw [sumar,convergen.2]
  have e : iterar d 1=1 ∨ iterar d 1=2 := by
    induction d with
    | zero => exact Or.inl rfl
    | succ i ih =>
      rw [sumar,iterar,iterar]
      rcases ih with h|h <;> rw [h] <;> decide
  rcases e with h|h <;> rw [h] <;> decide

attribute [local irreducible] T iterar QuinceMenos.pendientes x y z
variable {D : ℕ}

theorem separados (l : D≤44) : ¬grupo D x y := by
  intro g
  have c := no_antes
  rw [←llega] at c
  obtain ⟨_,j,_,e⟩ := CodexBCorteDeLaRed.llega p c (aumenta l g)
  exact nunca j (e.trans llega)

theorem falla (l : D≤44) : ¬completa D := fun h=>
  separados l ((h x y p q).mpr iguales)

theorem roto (l : D≤44) : ¬unica D := fun h=>separados l (h x y p q)

theorem hueco (l : D≤44) : ¬abarca D := fun h=>
  falla l (CodexBUmbralDeVentanas.suficiente h)

end CodexBFallaCuarentaYCuatro
#print axioms CodexBFallaCuarentaYCuatro.convergen
#print axioms CodexBFallaCuarentaYCuatro.enlaza
#print axioms CodexBFallaCuarentaYCuatro.iguales
#print axioms CodexBFallaCuarentaYCuatro.separados
#print axioms CodexBFallaCuarentaYCuatro.falla
#print axioms CodexBFallaCuarentaYCuatro.roto
#print axioms CodexBFallaCuarentaYCuatro.hueco
