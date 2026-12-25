import CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion

/- Codex B · R2103 · Avocetas. Una clasificación local con techo
binario, techo ternario y fallos cofinales vale para infinitas
traslaciones del mapa completo, incluso más allá de ambos techos
si se dispone de los dos extremos. -/
namespace CodexBAvocetasCopiasDeTodoElPlanoDesdeUnRectangulo
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)
open CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion (Todos Huecos divide positivo negativo unica_todos incompatibles)

def Veredicto (x J U : ℕ) := Unica x J U ∨ Huecos x J U

def Mismo (x y J U : ℕ) :=
  (Todos y J U ↔ Unica x J U) ∧ (Unica y J U ↔ Todos x J U)

variable {x J U F V M : ℕ}

theorem clasifica (v : Veredicto x J U) (m : modulo J U ∣ M) : Mismo x (x+M) J U := by
  rcases v with h|h
  · have h' := positivo h (le_refl J) (le_refl U) m
    exact ⟨⟨fun _=>h,fun _=>unica_todos h'⟩,⟨fun _=>unica_todos h,fun _=>h'⟩⟩
  have b := incompatibles h
  have b' := incompatibles (negativo h (le_refl J) (le_refl U) m)
  exact ⟨⟨fun a=>(b' a).elim,fun a=>(b (unica_todos a)).elim⟩,
    ⟨fun a=>(b' (unica_todos a)).elim,fun a=>(b a).elim⟩⟩

theorem cubre {j u : ℕ} (e : Unica x j u) (a : j≤J) (c : u≤U)
    (m : modulo j u ∣ M) : Mismo x (x+M) J U := by
  have p := positivo e a c m
  have q := positivo e a c (dvd_zero _)
  rw [add_zero] at q
  exact ⟨⟨fun _=>q,fun _=>unica_todos p⟩,⟨fun _=>unica_todos q,fun _=>p⟩⟩

theorem franja (t : 2≤U) (l : U≤V)
    (fin : Unica x F 2)
    (datos : J≤F → Veredicto x J U) (s : ℕ) :
    Mismo x (x+modulo F V*s) J U := by
  by_cases a : J≤F
  · exact clasifica (datos a) (dvd_mul_of_dvd_left (divide a l) _)
  exact cubre fin (le_of_not_ge a) t (dvd_mul_of_dvd_left (divide le_rfl (t.trans l)) _)

theorem plano (origen : 16≤J) (t : 2≤U) (prof : 16≤F)
    (fin : Unica x F 2) (inicio : Unica x 16 V)
    (datos : J≤F → U≤V → Veredicto x J U) (s : ℕ) :
    Mismo x (x+modulo F V*s) J U := by
  by_cases l : U≤V
  · exact franja t l fin (fun a=>datos a l) s
  exact cubre inicio origen (le_of_not_ge l) (dvd_mul_of_dvd_left (divide prof le_rfl) _)

end CodexBAvocetasCopiasDeTodoElPlanoDesdeUnRectangulo
#print axioms CodexBAvocetasCopiasDeTodoElPlanoDesdeUnRectangulo.clasifica
#print axioms CodexBAvocetasCopiasDeTodoElPlanoDesdeUnRectangulo.cubre
#print axioms CodexBAvocetasCopiasDeTodoElPlanoDesdeUnRectangulo.franja
#print axioms CodexBAvocetasCopiasDeTodoElPlanoDesdeUnRectangulo.plano
