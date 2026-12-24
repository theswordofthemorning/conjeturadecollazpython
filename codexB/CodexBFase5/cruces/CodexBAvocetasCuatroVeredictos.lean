import CodexBAvocetasSeisCasillas

/- Codex B · R736 · Avocetas. Con desfase cinco se dan los cuatro casos. Se calculan las tablas dentro del núcleo de Lean. -/
namespace CodexBAvocetasCuatroVeredictos
open CodexBAvocetasDelBitAlTramo (bit Plenas)
open CodexBAvocetasLaParteBaja (previa)
open CodexBAvocetasUnBloqueDecide (finito)
open CodexBAvocetasLaFechaDeUnaExcepcion (casilla Hay)
open CodexBAvocetasSeisCasillas (Existe alguna corte fecha resto)
set_option maxHeartbeats 4200000

theorem ninguno : ¬Existe 0 0 2 3 := by
  rw [←CodexBAvocetasSeisCasillas.decide]
  decide +kernel

theorem algunos : bit 0 0 13 11=false := by decide +kernel

theorem cada : bit 0 0 14 37=false := by decide +kernel

theorem largos : Plenas 0 0 0 1 := by rw [←finito];decide +kernel

theorem seis : ∀ r<6, previa 0 0 13 11 r=true ↔ r=0 ∨ r=1 ∨ r=3 := by decide +kernel

theorem tres (j : ℕ) : casilla 0 0 13 11 j=true ↔ j%6=0 ∨ j%6=1 ∨ j%6=3 := by
  have u := resto 0 0 13 11 (j%6) (j/6)
  rw [Nat.mod_add_div] at u
  rw [u,casilla,algunos,Bool.false_or]
  exact seis _ (Nat.mod_lt _ (by decide))

theorem fechas {j : ℕ} (l : 59≤j) :
    Hay 0 0 13 11 j ↔ j%6=0 ∨ j%6=1 ∨ j%6=3 := by
  have t : corte 0 0 13 11=59 := by rw [corte,algunos];decide +kernel
  rw [←fecha (t.le.trans l),tres]

theorem aislados : ¬Plenas 0 0 14 37 := by
  rw [←finito,cada]
  decide

end CodexBAvocetasCuatroVeredictos
#print axioms CodexBAvocetasCuatroVeredictos.ninguno
#print axioms CodexBAvocetasCuatroVeredictos.algunos
#print axioms CodexBAvocetasCuatroVeredictos.cada
#print axioms CodexBAvocetasCuatroVeredictos.largos
#print axioms CodexBAvocetasCuatroVeredictos.seis
#print axioms CodexBAvocetasCuatroVeredictos.tres
#print axioms CodexBAvocetasCuatroVeredictos.fechas
#print axioms CodexBAvocetasCuatroVeredictos.aislados
