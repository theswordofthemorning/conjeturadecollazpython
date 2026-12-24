import CodexBAvocetasCadaLlegadaALaCuarta

/- Codex B · R810 · Avocetas. Hay excepciones al catálogo inicial en cada profundidad desde 72. El conteo real supera entonces siempre la predicción cuadrática. -/
namespace CodexBAvocetasDesdeSetentaYDos
open CodexBAvocetasLaClasificacionYUnaCuarta (Cuarta)
open CodexBAvocetasCadaLlegadaALaCuarta (seis)
open CodexBAvocetasLaCuartaSeRepite (repite)
open CodexBAvocetasSeisConteosSeguidos (detecta halladas)
open CodexBAvocetasCincuentaYCuatro (prediccion)

theorem tramo (r : ℕ) (l : r<6) : ∃ i, Cuarta (72+r) i := by
  interval_cases r
  · exact ⟨_,seis.1.1⟩
  · exact ⟨_,seis.2.1.1⟩
  · exact ⟨_,seis.2.2.1⟩
  · exact ⟨_,seis.1.2⟩
  · exact ⟨_,seis.2.1.2⟩
  exact ⟨_,seis.2.2.2⟩

theorem siempre {d : ℕ} (l : 72≤d) : ∃ i, Cuarta d i := by
  obtain ⟨b,h⟩ := tramo ((d-72)%6) (by omega)
  rw [show 72+(d-72)%6=70+(d-72)%6+2 by omega] at h
  have g := repite h ((d-72)/6)
  rwa [show 70+(d-72)%6+6*((d-72)/6)+2=d by omega] at g

theorem supera {j : ℕ} (l : 70≤j) : prediccion j<(halladas j).card := by
  obtain ⟨i,e⟩ := siempre (show 72≤j+2 by omega)
  exact detecta e

end CodexBAvocetasDesdeSetentaYDos
#print axioms CodexBAvocetasDesdeSetentaYDos.tramo
#print axioms CodexBAvocetasDesdeSetentaYDos.siempre
#print axioms CodexBAvocetasDesdeSetentaYDos.supera
