import CodexBAvocetasElCodigoCompletoDeLosDosImpares

/- Codex B · R804 · Avocetas. Las dos familias de peso cero comparten el mismo índice y ocupan dos fechas consecutivas de cada seis. -/
namespace CodexBAvocetasDosSemillasDePotencias
open CodexBAvocetasFilaDeUves (V)
open CodexBAvocetasSeisFechasSinImpares (fase fase_iff)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def indice (t : ℕ) := (2^(6*t+3)-8)/18

theorem tabla : ∀ r<6, 2^r%9=8 ↔ r=3 := by decide

theorem tres (m : ℕ) : 2^m%9=8 ↔ m%6=3 := by
  simpa only [fase,mul_one] using (fase_iff m 1).symm.trans
    (show fase m 1 ↔ m%6=3 by rw [fase,mul_one];exact tabla _ (by omega))

theorem potencia (i m : ℕ) :
    V i=2^m ↔ ∃ t, m=6*t+3 ∧ i=indice t := by
  unfold V CodexBTodasLasClasesEnCadaLinea.linea
  constructor
  · intro h
    have l := (tres m).mp (by omega)
    refine ⟨m/6,by omega,?_⟩
    rw [indice,show 6*(m/6)+3=m by omega]
    omega
  rintro ⟨t,rfl,rfl⟩
  have v := (tres (6*t+3)).mpr (by omega)
  rw [indice,pow_add]
  rw [pow_add] at v
  omega

end CodexBAvocetasDosSemillasDePotencias
#print axioms CodexBAvocetasDosSemillasDePotencias.tabla
#print axioms CodexBAvocetasDosSemillasDePotencias.tres
#print axioms CodexBAvocetasDosSemillasDePotencias.potencia
