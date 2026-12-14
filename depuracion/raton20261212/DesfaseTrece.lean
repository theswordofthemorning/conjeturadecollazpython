/- Los dos relojes libres son pertinentes incluso para la fila 27. -/
import DiferenciaTrece
namespace DesfaseTrece
open Salidas MapaFamilias

theorem opuestos (j : Nat) : iterar j 1 ≠ iterar j 2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [iterar, iterar, show T 1=2 by decide,show T 2=1 by decide]
    exact Ne.symm ih

theorem separados {x y h : Nat} (ha : iterar h x=1) (hb : iterar h y=2) :
    ∀ j, iterar j x ≠ iterar j y := by
  intro j he
  apply opuestos j
  rw [← ha,← hb,← sumar,← sumar, Nat.add_comm h j, sumar, sumar, he]

def mayor := familia 27 3747688
def menor := familia 27 1873827
def Y := 3^19*1737-1
def X := 3^6*1737-1

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem ejemplo :
    menor < mayor ∧ iterar 5 mayor + 1 = 2^19*1737 ∧
    iterar 24 mayor=Y ∧ iterar 23 menor=X ∧
    iterar (24+238) mayor=56 ∧ iterar (23+43) menor=56 ∧
    ∀ j, iterar j Y ≠ iterar j X := by
  have h1 : iterar 24 mayor=Y := by decide
  have h2 : iterar 23 menor=X := by decide
  refine ⟨by decide,by decide,h1,h2,?_,?_,?_⟩
  · rw [sumar,h1]
    decide
  · rw [sumar,h2]
    decide
  · exact separados (h:=252) (by decide) (by decide)

theorem desde_origen :
    familia 27 300963 < familia 27 601960 ∧
    iterar 5 (familia 27 601960)+1 = 2^19*279 ∧
    iterar 24 (familia 27 601960)+1 = 3^19*279 ∧
    iterar 23 (familia 27 300963)+1 = 3^6*279 ∧
    iterar 159 (familia 27 601960) = 692 ∧ iterar 74 (familia 27 300963) = 692 ∧
    ∀ j, iterar j (familia 27 601960) ≠ iterar j (familia 27 300963) := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    separados (h:=183) (by decide) (by decide)⟩

#print axioms ejemplo
#print axioms desde_origen
end DesfaseTrece
