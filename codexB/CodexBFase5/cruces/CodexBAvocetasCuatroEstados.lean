import CodexBAvocetasDosParejas

/- Codex B · R665 · Avocetas. Para cada origen la señal tarda un tiempo desconocido en arrancar o permanece apagada. Después de arrancar, el período es exactamente cuatro. -/
namespace CodexBAvocetasCuatroEstados
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBAvocetasDosParejas
open CodexBAvocetasDosFases (uno)
open IgualdadIdentitaria (LlegaA1 llega_a_1_iff)
open CodexBElSaldoDeImparesAlLlegarAUno (cita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {x h d k : ℕ}

theorem fallo (a : 0<x) (l : ¬LlegaA1 x) (d k : ℕ) : ¬Senal x d k := by
  intro t
  apply l
  apply (llega_a_1_iff _).mpr
  exact (CodexBIdentidad.shortcut ..).mpr ⟨d,0,by rw [iterar];exact ((detector a ..).mp t).1⟩

theorem calendario (a : 0<x) (l : iterar h x=1) (t k : ℕ) :
    Senal x (h+t) k ↔ t%2=0 ∧ (peso h x+t/2+k)%2=0 := by
  rw [detector a,sumar,Cota.sumaPeso,l,(uno t).1,(uno t).2]
  omega

theorem turno (a : 0<x) (l : iterar h x=1) (n k : ℕ) :
    Senal x (h+2*n) k ↔ (peso h x+n+k)%2=0 := by
  rw [calendario a l]
  omega

theorem repite (a : 0<x) (l : iterar h x=1) (u : h≤d) (k : ℕ) :
    Senal x (d+4) k ↔ Senal x d k := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [add_assoc,calendario a l,calendario a l]
  omega

theorem multiplo (a : 0<x) (l : Senal x d k) (t : ℕ) :
    Senal x (d+t) k ↔ t%4=0 := by
  have b := (detector a ..).mp l
  rw [calendario a b.1]
  omega

theorem siempre (a : 0<x) : ∃ H, ∀ d≥H, ∀ k, Senal x (d+4) k ↔ Senal x d k := by
  by_cases u : LlegaA1 x
  · obtain ⟨h,l⟩ := cita u
    exact ⟨h,fun _ g k=>repite a l g k⟩
  exact ⟨0,fun d _ k=>iff_of_false (fallo a u _ _) (fallo a u _ _)⟩

theorem inician (a : 0<x) (k : ℕ) :
    LlegaA1 x ↔ ∃ d, Senal x d k := by
  constructor
  · intro u
    obtain ⟨h,l⟩ := cita u
    exact ⟨h+2*((peso h x+k)%2),(turno a l ..).mpr (by omega)⟩
  rintro ⟨d,t⟩
  exact Classical.byContradiction fun u=>fallo a u d k t

end CodexBAvocetasCuatroEstados
#print axioms CodexBAvocetasCuatroEstados.fallo
#print axioms CodexBAvocetasCuatroEstados.calendario
#print axioms CodexBAvocetasCuatroEstados.turno
#print axioms CodexBAvocetasCuatroEstados.repite
#print axioms CodexBAvocetasCuatroEstados.multiplo
#print axioms CodexBAvocetasCuatroEstados.siempre
#print axioms CodexBAvocetasCuatroEstados.inician
