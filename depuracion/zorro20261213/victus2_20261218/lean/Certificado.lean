import Level.Descent.Thresholds.Visits

/-!
Auditoría del enunciado anunciado por Rahil Banthia en 13d5a77337e2.
Se escribe el mapa ordinario y el umbral de forma explícita. El parámetro
p está cuantificado antes de elegir la progresión. El inicio cuenta como
visita de tiempo cero. No se impone un plazo para la visita.
-/
namespace VerificacionBanthia
open Finset Filter Topology
open scoped Classical

def paso (n : ℕ) := if n % 2 = 0 then n / 2 else 3*n+1
def visita (R x : ℕ) : Prop :=
  ∃ j : ℕ, 0 < paso^[j] x ∧ paso^[j] x < 2^R
noncomputable def frecuencia (R u r N : ℕ) : ℝ :=
  ((#{i ∈ range N | visita R (u*i+r)}) : ℝ) / N

theorem umbral_565 :
    ∃ p : ℝ, (99901 : ℝ) / 100000 < p ∧ ∀ u r : ℕ, r < u →
      Tendsto (frecuencia 565 u r) atTop (𝓝 p) :=
  CollatzLocal.Descent.Record.visits_565

theorem umbral_640 :
    ∃ p : ℝ, (999671 : ℝ) / 1000000 < p ∧ ∀ u r : ℕ, r < u →
      Tendsto (frecuencia 640 u r) atTop (𝓝 p) :=
  CollatzLocal.Descent.Record.visits_640

theorem naturales_y_212383 :
    ∃ p : ℝ, 99901 / 100000 < p ∧
      Tendsto (frecuencia 565 1 0) atTop (𝓝 p) ∧
      Tendsto (frecuencia 565 589824 212383) atTop (𝓝 p) := by
  obtain ⟨p,hp,h⟩ := umbral_565
  exact ⟨p,hp,h 1 0 (by decide),h 589824 212383 (by decide)⟩

#print paso
#print visita
#print frecuencia
#check CollatzLocal.Descent.Record.visits_565
#check CollatzLocal.Descent.Record.visits_640
#check naturales_y_212383
#print axioms CollatzLocal.Descent.Record.visits_565
#print axioms CollatzLocal.Descent.Record.visits_640
#print axioms umbral_565
#print axioms umbral_640
#print axioms naturales_y_212383
end VerificacionBanthia
