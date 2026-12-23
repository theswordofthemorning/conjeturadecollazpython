import CodexBIdentidadEnCuatroFilas

/- Codex B · R204. Las subidas se leen en los dos sentidos,
   ya sin restricciones adicionales. Un mínimo sólo puede
   estar en 25 casillas y los enlaces restantes en otras 12. -/
namespace CodexBVallesYAltos
open CodexBAntesDeDosImpares (sigue valor)
open CodexBCuatroFormulasParaTodos (baja exacta donde regla)
open CodexBDosSustituciones (Regla)
open CodexBInicioDeUnaSubida (Entra crece imagen inyectiva)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {r s t : ℕ}
set_option maxHeartbeats 1900000

def Sube (r : ℕ) := r%2=0 ∨ r%8=7
def Valle (r : ℕ) := ¬Entra r ∧ Sube r
def Alto (r : ℕ) := Entra r ∧ ¬Sube r
def previo (r : ℕ) := if r%3=0 then 2*(r/3) else 8*(r/9)+7

instance (r : ℕ) : Decidable (Entra r) := by unfold Entra;infer_instance
instance (r : ℕ) : Decidable (Sube r) := by unfold Sube;infer_instance
instance (r : ℕ) : Decidable (Valle r) := by unfold Valle;infer_instance
instance (r : ℕ) : Decidable (Alto r) := by unfold Alto;infer_instance

theorem anterior (p : 0<r) (e : Entra r) :
    0<previo r ∧ previo r<r ∧ Sube (previo r) ∧ sigue (previo r)=r := by
  have h : Regla (previo r) r := by
    unfold previo
    split
    next g => exact .inl ⟨r/3,rfl,by omega⟩
    next g => exact .inr ⟨r/9,rfl,by have := e.resolve_left g;omega⟩
  have a : 0<previo r := by unfold previo;split <;> omega
  have b := crece a h
  exact ⟨a,b,(donde a).mp (by rw [regla h];exact b),regla h⟩

theorem revierte (p : 0<r) (h : Sube r) : Entra (sigue r) ∧ previo (sigue r)=r := by
  have l := (donde p).mpr h
  have g := (exacta p).mp l
  have t := anterior (p.trans l) (imagen g)
  have a := (exacta t.1).mp ((donde t.1).mpr t.2.2.1)
  rw [t.2.2.2] at a
  exact ⟨imagen g,inyectiva a g⟩

theorem desciende (p : 0<r) (h : ¬Sube r) : sigue r<r ∧ 32*sigue r≤27*r+7 :=
  baja p (fun e=>h ((donde p).mp e))

theorem minimo (h : Valle r) : 0<r := by have e := h.1;unfold Entra at e;omega
theorem cumbre (h : Alto r) : 0<r := by have e := h.2;unfold Sube at e;omega

theorem periodo (r : ℕ) : (Valle r ↔ Valle (r%72)) ∧ (Alto r ↔ Alto (r%72)) := by
  unfold Valle Alto Entra Sube
  rw [Nat.mod_mod_of_dvd _ (by decide : 3∣72),Nat.mod_mod_of_dvd _ (by decide : 9∣72),
      Nat.mod_mod_of_dvd _ (by decide : 2∣72),Nat.mod_mod_of_dvd _ (by decide : 8∣72)]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem cantidad :
    ((Finset.range 72).filter Valle).card=25 ∧ ((Finset.range 72).filter Alto).card=12 := by
  decide +kernel

end CodexBVallesYAltos
#print axioms CodexBVallesYAltos.anterior
#print axioms CodexBVallesYAltos.revierte
#print axioms CodexBVallesYAltos.desciende
#print axioms CodexBVallesYAltos.periodo
#print axioms CodexBVallesYAltos.cantidad
