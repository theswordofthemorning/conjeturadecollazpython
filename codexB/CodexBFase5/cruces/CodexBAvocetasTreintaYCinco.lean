import CodexBAvocetasLevantarElReflejo

/- Codex B · R685 · Avocetas. Cincuenta y cuatro certificados llevan cualquier unidad a una posición derecha irreducible por seis mitades. En los treinta y cinco pasos se consumen dos impares. -/
namespace CodexBAvocetasTreintaYCinco
open CodexBAvocetasReflejo (retro)
open CodexBAvocetasPesoReflejado (cuenta)
open CodexBAvocetasDosBordes (W)
open CodexBAvocetasLevantarElReflejo (alzar)
attribute [local irreducible] CodexBAvocetasReflejo.retro CodexBAvocetasPesoReflejado.cuenta
set_option maxHeartbeats 3200000

def semillas : List ℕ :=
  [0, 212097150, 424194313, 0, 848388603, 1060485755,
   0, 1484680054, 1696777206, 0, 2120971510, 2333068655,
   0, 2757366518, 2969360118, 0, 3393554811, 3605651759,
   0, 4029845883, 4241943059, 0, 4666137334, 4931258747,
   0, 5302428760, 5514525961, 0, 5938746102, 6150817363,
   0, 6575011663, 6787108813, 0, 7211303215, 7423400265,
   0, 7849251574, 8059691766, 0, 8483887635, 8695983167,
   0, 9226226043, 9332274618, 0, 9756468919, 9968566070,
   0, 10392760371, 10604857723, 0, 11029051823, 11241148975,
   0, 11665343273, 11880754441, 0, 12301634825, 12513731887,
   0, 12964438319, 13150036271, 0, 13574217627, 13786314777,
   0, 14210509078, 14425920246, 0, 14846800529, 15058897683,
   0, 15483091987, 15695189131, 0, 16119383433, 16331480582,
   0, 16755674889, 16967784979]

def base (r : ℕ) := (semillas[r]?).getD 0
def codigo (y : ℕ) := base (y%81)+2^34*(y/81)

theorem tabla : ∀ r<81, r%3≠0 →
    retro 35 (W (base r))=r ∧ cuenta 35 (W (base r))=2 ∧ (base r)%64≠35 := by
  decide +kernel

theorem identidad (y : ℕ) :
    W (codigo y)=W (base (y%81))+2^35*(9*(y/81)) := by unfold codigo W;ring

theorem codifica {y : ℕ} (v : y%3≠0) :
    retro 35 (W (codigo y))=y ∧ cuenta 35 (W (codigo y))=2 ∧ ∀ j,codigo y≠64*j+35 := by
  obtain ⟨a,b,f⟩ := tabla (y%81) (Nat.mod_lt y (by decide)) (by omega)
  rw [identidad,(alzar ..).1,(alzar ..).2,a,b]
  unfold codigo
  refine ⟨?_,rfl,fun j g=>?_⟩ <;> omega

end CodexBAvocetasTreintaYCinco
#print axioms CodexBAvocetasTreintaYCinco.tabla
#print axioms CodexBAvocetasTreintaYCinco.identidad
#print axioms CodexBAvocetasTreintaYCinco.codifica
