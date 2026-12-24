import CodexBLaPruebaQueFaltaEnUnaBanda

/- Codex B · R300. Se reutiliza el mismo vector de nivel 20.
   El núcleo certifica los tres pesos y el argumento infinito.
   Las 3^19 filas y los límites del vector se cotejan externamente. -/
namespace CodexBCuarentaYUnoDeCuarentaYCinco
open IndiceOnce.Conos (Pesos Finita)
open CodexBTamanoEnCadaFranja (Cota tabla)
open CodexBLaHuellaDeOtraClase (HayPocas una_franja)
open CodexBEncuentroDieciseis (viajero)
open CodexBLaPruebaQueFaltaEnUnaBanda (Ensayos equivale)
open IgualdadIdentitaria (Collatz)
variable {v : ℕ → ℕ} {M m a : ℕ}
set_option maxHeartbeats 1450000

def Filas (v : ℕ → ℕ) :=
  Finita 387420489 16777216 4744345 12908828 24274964 8387342 v ∧
  ∀ j, j<1162261467 → 2127≤v j

theorem pesos : Pesos 41 45 16777216 4744345 12908828 24274964 :=
  ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem cota (h : Filas v) : Cota 41 45 8387342 2127 :=
  tabla pesos h.1 h.2

theorem bandas (h : Filas v) (c : 0<M) (u : 0<m) :
    Collatz ↔ HayPocas M m 41 45 :=
  una_franja (by decide) (cota h) (by decide) c u

theorem mapa (h : Filas v) (u : 0<m)
    (d : 589824∣M) (r : viajero a) (l : a<M) :
    Collatz ↔ Ensayos M a m 41 45 :=
  equivale (cota h) (by decide) (by decide) u d r l

end CodexBCuarentaYUnoDeCuarentaYCinco
#print axioms CodexBCuarentaYUnoDeCuarentaYCinco.pesos
#print axioms CodexBCuarentaYUnoDeCuarentaYCinco.cota
#print axioms CodexBCuarentaYUnoDeCuarentaYCinco.bandas
#print axioms CodexBCuarentaYUnoDeCuarentaYCinco.mapa

