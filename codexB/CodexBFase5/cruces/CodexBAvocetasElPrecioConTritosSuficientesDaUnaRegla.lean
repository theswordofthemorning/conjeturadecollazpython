import CodexBAvocetasSieteIdentidadesEnUnSoloOrigen

/- Codex B · R2127 · Avocetas. Un visitante que cabe por precio
ya da una regla sobre el borde. Si el origen había bajado se usa
esa bajada, aunque el visitante elegido no fuese menor. -/
namespace CodexBAvocetasElPrecioConTritosSuficientesDaUnaRegla
open Salidas (iterar)
open Reinicios (peso)
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasLaCitaYLosPesosDanLaReglaEnLaEsquina (regla)
open CodexBAvocetasElSumandoDeLaColumna (identidad)
open CodexBAvocetasLosPrefijosNecesariosEnUnaEsquina (siempre)
open CodexBAvocetasUnaLlegadaDeCadaLadoDelOrigen (orden)
open CodexBAvocetasLaReservaExcluyeTodaDerrotaConLosTritosDisponibles (Cabe)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (positivo)

variable {x y d k J U H : ℕ}

theorem descenso (a : d≤J) (e : iterar d x < x) (U : ℕ) : Unica x J U := by
  have p : 0<x := by omega
  have w : 3^peso d x ≤ 2^d := by
    apply le_of_mul_le_mul_right _ p
    calc
      _ ≤ 2^d*iterar d x := by rw [identidad]; omega
      _ ≤ 2^d*x := Nat.mul_le_mul_left _ e.le
  exact regla (d:=d) (k:=0) (w:=peso d x) (p:=0) a (Nat.zero_le _)
    (by simpa using w) (BasesPadres.positivo d x p) e rfl rfl rfl

theorem vale (a : borde H<x) (b : J≤H) (l : k≤H) (h : Cabe x J k U) :
    Unica x J U := by
  by_cases t : ∃d<J,iterar d x < x
  · obtain ⟨d,c,e⟩ := t
    exact descenso c.le e U
  have z := siempre (a:=x) a b le_rfl (fun d w _=>le_of_not_gt fun r=>t ⟨d,w,r⟩)
  obtain ⟨y,e,g,f⟩ := h
  have u : y<x := by
    rcases f with r|r
    · exact lt_of_not_ge fun q=>r.not_ge (orden a b l z le_rfl q e)
    exact r.2
  exact regla (d:=J) (k:=k) (w:=peso J x) (p:=peso k y) le_rfl (by rw [Nat.add_comm];exact g)
    (f.elim (fun s=>s.le) (fun s=>s.1.le)) (positivo (by omega : 0<x) e) u e rfl rfl

end CodexBAvocetasElPrecioConTritosSuficientesDaUnaRegla
#print axioms CodexBAvocetasElPrecioConTritosSuficientesDaUnaRegla.descenso
#print axioms CodexBAvocetasElPrecioConTritosSuficientesDaUnaRegla.vale
