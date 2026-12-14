/- Los dos cortes de la comparación separada por catorce exponentes. -/
import RelojCimas

namespace PodaM
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384

theorem vacia : candidatos 29 1 15 1 ((3^16-1)/8) = [] := by decide +kernel

theorem cuatro : candidatos 30 1 15 1 ((3^16-1)/8) =
    [986303784,363067176,934150456,33140024] := by decide +kernel

#print axioms vacia
#print axioms cuatro
end PodaM
