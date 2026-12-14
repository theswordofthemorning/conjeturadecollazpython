/- La declaración final usa el módulo comprobado de la revisión
   indicada en VERIFICACION_ABC.md. Lean 4.34.1, sin axiomas añadidos. -/
import OAI.NumberTheory.ABC.Rational.Reduction
import OAI.NumberTheory.ABC.FiniteObstruction
import FasesUnion
namespace Camaleonas.Uniones
open OAI.NumberTheory.ABC Salidas TresUnos

theorem dos_periodos (δ : ℝ) (he : 0<δ) :
    ∃ K : ℝ, 0<K ∧ ∀ x h r g j s : ℕ, Tramo x h r →
      Tramo (iterar g (iterar (h+r) x)) j s →
      (2:ℝ)^((↑(h+r+(j+s):ℕ):ℝ)-δ*total h r g j s) ≤
        K*3^(2*(h+j))*(x+1)*(3/2)^peso g (iterar (h+r) x) := by
  obtain ⟨K,hK,hp⟩ := dos (Rational.reduction finite_obstruction) he
  exact ⟨K,hK,fun _ _ _ _ _ _ ha hb => hp _ _ _ _ _ _ ⟨ha,hb⟩⟩

theorem dos_con_enlace (δ : ℝ) (he : 0<δ) :
    ∃ K : ℝ, 1≤K ∧ ∀ x h r g j s : ℕ, Palabras x h r g j s →
      (2:ℝ)^((1-δ)*total h r g j s) ≤ K*3^(h+j)*(x+1)*↑(max 1 (enlace h r g j x).natAbs) :=
  exacta (Rational.reduction finite_obstruction) he

open CambiosFantasma
open PuenteFases (referencia)

theorem dos_referencias (δ : ℝ) (he : 0<δ) :
    ∃ K : ℝ, 1≤K ∧ ∀ x n a g m b : ℕ, 0<x → Sigue n x a →
      Sigue m (iterar g (iterar n x)) b →
      (2:ℝ)^((1-δ)*↑(n+(g+m):ℕ)) ≤ K*↑(x+a:ℕ)*↑(max 1 (salto x n a g b).natAbs) :=
  negativas (Rational.reduction finite_obstruction) he

theorem dos_fantasmas (δ : ℝ) (he : 0<δ) :
    ∃ K : ℝ, 1≤K ∧ ∀ x n a m b : ℕ, 0<x → Sigue n x a → Sigue m (iterar n x) b →
      (2:ℝ)^((1-δ)*↑(n+m:ℕ))≤K*↑(x+a:ℕ)*↑(max 1 ((b:ℤ)-referencia n a).natAbs) :=
  dos_copias (Rational.reduction finite_obstruction) he

theorem quince_fases (δ : ℝ) (he : 0<δ) (hu : δ<1) :
    ∃ A : ℝ, 0≤A ∧ ∀ x : ℕ, ∀ cs : List CambiosFantasma.Tramo,
      0<x → Valida cs → Imitacion x cs →
      velocidad*pasos cs≤(razon δ^((cs.length+1)/2)-1)*(A+Real.log ((x:ℝ)+1)) :=
  quince (Rational.reduction finite_obstruction) he hu

#print Camaleonas.Uniones.Tramo
#print Mismas
#print total
#print enlace
#check dos_periodos
#check dos_con_enlace
#print Sigue
#print PuenteFases.F
#print CambiosFantasma.Imitacion
#print Valida
#print fases
#print velocidad
#print tarifa
#print razon
#check dos_referencias
#check dos_fantasmas
#check quince_fases
#print axioms dos_referencias
#print axioms dos_fantasmas
#print axioms quince_fases
#print axioms dos_periodos
#print axioms dos_con_enlace
end Camaleonas.Uniones
