import CodexBRadios35655
import CodexBFiltro35655

/- Codex B · El primer descenso numérico, la primera capa de
   cruce con W menor y el número de enlaces son preguntas distintas. -/
namespace CodexBSieteHastaUnMenor
open Salidas (T iterar)
open CodexBEncuentroDieciseis (viajero)
open CodexBAlcanceDeUnRelevo (radio crece)
open CodexBCadenaDeRelevos (cadena arma)
open CodexBRadios35655
open CodexBFiltro35655 (primera segunda)
variable {x y i j n : ℕ}
set_option maxHeartbeats 3000000

theorem llegada : iterar 158 35655=1865 ∧ iterar 66 33951=1865 ∧
    iterar 169 35655=665 ∧ iterar 22 5247=665 := by decide +kernel
theorem bajada : iterar 135 35655=29405 ∧
    ∀ a : Fin 135, 35655 ≤ iterar a.val 35655 := by decide +kernel

attribute [local irreducible] T iterar radio QuinceMenos.pendientes

theorem capa (p : viajero y) (d : y<35655) (e : iterar i 35655=iterar j y) :
    158≤ i := le_of_not_gt (fun h=>primera p d (by omega) e)

theorem izquierda : cadena 45 7 35655 33951 := by
  have e := llegada
  exact arma padre otro ⟨5,1,rfl,158,by rw [r5];decide,66,by rw [derecha],e.1.trans e.2.1.symm⟩

theorem segunda_ruta : cadena 45 7 35655 5247 := by
  have e := llegada
  exact arma padre final ⟨6,0,rfl,169,by rw [r6];decide,22,by rw [radio];decide,
    e.2.2.1.trans e.2.2.2.symm⟩

theorem necesario (p : viajero y) (d : y<35655) (f : cadena 45 n 35655 y) : 7≤n := by
  by_contra! g
  cases n with
  | zero => rw [cadena] at f;omega
  | succ n =>
    obtain ⟨k,l,r,i,a,j,b,e⟩ := CodexBDistanciaDeLaRed.reduce f
    have h := capa p d e
    have m : 4<k := by
      by_contra! t
      have u := a.trans ((monotone_nat_of_le_succ (crece 45 35655)) t)
      rw [r4] at u
      omega
    rw [show k=5 by omega,r5] at a
    rw [show l=0 by omega,radio] at b
    exact segunda p d a b e

end CodexBSieteHastaUnMenor
#print axioms CodexBSieteHastaUnMenor.bajada
#print axioms CodexBSieteHastaUnMenor.capa
#print axioms CodexBSieteHastaUnMenor.izquierda
#print axioms CodexBSieteHastaUnMenor.segunda_ruta
#print axioms CodexBSieteHastaUnMenor.necesario
