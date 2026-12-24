import CodexBAvocetasVeinticuatroListasHaciaAtras

/- Codex B · R877 · Avocetas. Los residuos de D módulo ocho son 1 o 3. Con cinco bits se verifica qué lista usa sólo los dos niveles inmediatamente superiores. -/
namespace CodexBAvocetasLaEleccionDeCincoBits
open CodexBAvocetasDiferencias (Fila nula_iff)
variable {a b i j k v z D x w d y : ℕ} {f g : Fila}

open CodexBAvocetasBorrarLasParejasDeIndices (lee Pareja junta extremos)
open Salidas (T iterar)
open Reinicios (peso alzar)

open CodexBAvocetasCuatroListasParaTresNiveles
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {l : List Orden}

open CodexBAvocetasBorrarLasParejasDeIndices (reduce conserva)
variable {r m N : ℕ}

open CodexBAvocetasVeinticuatroListasHaciaAtras (banco resultado)

def Admitida (D z : ℕ) (t : Orden) :=
  let W := t.2.1+peso t.1 (D*t.2.2+z)
  t.1≤5 ∧ t.2.2<salto t ∧ 1≤W ∧ W≤2

def Sirve (D z : ℕ) (l : List Orden) := ∀ t∈l, Admitida D z t

instance (D z : ℕ) (t : Orden) : Decidable (Admitida D z t) := by
  unfold Admitida
  dsimp only
  infer_instance

instance (D z : ℕ) (l : List Orden) : Decidable (Sirve D z l) := by
  unfold Sirve
  infer_instance

def Cubre (D z r : ℕ) := (D%8=1 ∨ D%8=3) → 8∣D*r+z → ∃ l∈banco r, Sirve D z l

instance (D z r : ℕ) : Decidable (Cubre D z r) := by unfold Cubre;infer_instance

set_option maxHeartbeats 32000000
set_option maxRecDepth 5000

theorem finita : ∀ D<32, ∀ z<32, ∀ r<8, Cubre D z r := by decide +kernel

theorem potencia (w : ℕ) : 3^w%8=1 ∨ 3^w%8=3 := by
  induction w with
  | zero => decide
  | succ w ih => rw [pow_succ];omega

end CodexBAvocetasLaEleccionDeCincoBits
#print axioms CodexBAvocetasLaEleccionDeCincoBits.finita
#print axioms CodexBAvocetasLaEleccionDeCincoBits.potencia
