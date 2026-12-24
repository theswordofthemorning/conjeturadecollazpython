import CodexBAvocetasTramosFueraDeLaVentana

/- Codex B · R717 · Avocetas. Las columnas observadas en d igual a 8 y 11 producen dos familias de bloques de citas libres con desfases nueve y diez, en sentidos contrarios. -/
namespace CodexBAvocetasNueveYDiez
open CodexBAvocetasUnaColisionQueSeLevanta (Paso)
open CodexBAvocetasTramosFueraDeLaVentana (Fuera Bloque puntual bloques)
open CodexBAvocetasFilaDeUves (Libre)

theorem nueve : Paso 4 2 3 3 2780 30 575478048696325632 7377923701234944 := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem diez : Paso 5 3 2 2 2447 116
    54190520773012813721476772079042191299834600618904147260416
    389859861676351177852350878266490584890896407330245663744 := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem noventa_y_una : Fuera 8 91 4 2 3 :=
  puntual (j:=4) nueve.inicial (by constructor <;> decide +kernel) (by decide)

theorem novecientas : Fuera 11 966 5 3 2 :=
  puntual (j:=6) diez.inicial (by constructor <;> decide +kernel) (by decide)

theorem ambas (L : ℕ) : ∃ H, ∀ d≥H, Bloque d L 4 2 3 ∧ Bloque d L 5 3 2 := by
  obtain ⟨a,f⟩ := bloques nueve L
  obtain ⟨b,g⟩ := bloques diez L
  exact ⟨max a b,fun d v=>⟨f d (by omega),g d (by omega)⟩⟩

theorem libres {d i : ℕ} (t : Fuera d i 4 2 3 ∨ Fuera d i 5 3 2) :
    Libre d i 0 := by
  rcases t with h|h
  · exact ⟨d+5,le_rfl,d-4,by omega,h.1⟩
  exact ⟨d-5,by omega,d+5,le_rfl,h.1.symm⟩

end CodexBAvocetasNueveYDiez
#print axioms CodexBAvocetasNueveYDiez.nueve
#print axioms CodexBAvocetasNueveYDiez.diez
#print axioms CodexBAvocetasNueveYDiez.noventa_y_una
#print axioms CodexBAvocetasNueveYDiez.novecientas
#print axioms CodexBAvocetasNueveYDiez.ambas
#print axioms CodexBAvocetasNueveYDiez.libres
