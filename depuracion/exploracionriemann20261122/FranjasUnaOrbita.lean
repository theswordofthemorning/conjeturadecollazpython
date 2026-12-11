import VicunasMenores

namespace FranjasUnaOrbita

open VicunasMenores

/-- Un paso que permanece en la franja determina en qué lado cae la entrada. -/
theorem corte_entrada (X x : ℕ) (bajo : X ≤ T x) (alto : T x ≤ 3*X) :
    (x%2=0 ↔ 2*X ≤ x) ∧ (x%2=1 ↔ x < 2*X) := by
  unfold T at bajo alto
  split at bajo <;> rename_i h <;> simp [h] at alto <;> omega

/-- Al ordenar las imágenes, el bloque par precede estrictamente al impar. -/
theorem corte_imagen (X u v : ℕ) (hu : u ≤ 3*X) (hv : X ≤ v)
    (par : u%2=0) (impar : v%2=1) : T u < T v := by
  simp [T,par,show v%2≠0 by omega]
  omega

theorem orden_por_rama (u v : ℕ) (h : u<v) (e : u%2=v%2) : T u<T v := by
  unfold T
  split <;> split <;> omega

/-- Dos niveles consecutivos de dos valores permiten a lo sumo tres aristas:
si los niveles inferiores coinciden falta alto-bajo, si suben falta bajo-alto. -/
theorem transicion_doble (a b : ℤ) :
    ¬ (((a+1 ≤ b) ∧ (b ≤ a+2)) ∧ ((a ≤ b+1) ∧ (b+1 ≤ a+1))) := by
  omega

/-- El conteo de salidas de k pasos convierte el corte en longitud física. -/
theorem longitud (k L : ℕ) (h : L-k+1≤k+1) (pos : k≤L) : L≤2*k := by omega

end FranjasUnaOrbita

#print axioms FranjasUnaOrbita.corte_entrada
#print axioms FranjasUnaOrbita.corte_imagen
#print axioms FranjasUnaOrbita.orden_por_rama
#print axioms FranjasUnaOrbita.transicion_doble
#print axioms FranjasUnaOrbita.longitud
