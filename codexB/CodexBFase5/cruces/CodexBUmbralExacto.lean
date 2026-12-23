import CodexBDosRelevos
import CodexBFallaCuarentaYCuatro

/- Codex B · El umbral exacto de los encuentros entre los 6800
   padres para recuperar la igualdad identitaria de los viajeros. -/
namespace CodexBUmbralExacto
open CodexBUmbralDeVentanas (abarca completa unica suficiente equivale representa)
open CodexBDosRelevos (cuarenta_y_cinco)
open CodexBFallaCuarentaYCuatro (falla hueco)
open CodexBEncuentroDieciseis (viajero)
open CodexBRedDePlazo (grupo)
open IgualdadIdentitaria (Identicos Collatz)
variable {D x y : ℕ}

theorem fechas : abarca D ↔ 45≤D := by
  constructor
  · intro h
    by_contra! l
    exact hueco (by omega : D≤44) h
  intro l z p
  obtain ⟨w,q,i,b,e⟩ := cuarenta_y_cinco z p
  exact ⟨w,q,i,b.trans_le l,e⟩

theorem umbral : completa D ↔ 45≤D := by
  constructor
  · intro h
    by_contra! l
    exact falla (by omega : D≤44) h
  exact fun l=>suficiente (fechas.mpr l)

theorem identidad (p : viajero x) (q : viajero y) : grupo 45 x y ↔ Identicos x y :=
  (umbral.mpr le_rfl) x y p q

theorem representante (l : 0<x) : ∃ y, viajero y ∧ Identicos x y :=
  representa cuarenta_y_cinco l

theorem problema : unica D ↔ 45≤D ∧ Collatz := by
  constructor
  · intro h
    have l : 45≤D := by
      by_contra! e
      exact CodexBFallaCuarentaYCuatro.roto (by omega : D≤44) h
    exact ⟨l,(equivale (fechas.mpr l)).mp h⟩
  exact fun h=>(equivale (fechas.mpr h.1)).mpr h.2

theorem collatz : unica 45 ↔ Collatz := equivale cuarenta_y_cinco

end CodexBUmbralExacto
#print axioms CodexBUmbralExacto.fechas
#print axioms CodexBUmbralExacto.umbral
#print axioms CodexBUmbralExacto.identidad
#print axioms CodexBUmbralExacto.representante
#print axioms CodexBUmbralExacto.problema
#print axioms CodexBUmbralExacto.collatz
