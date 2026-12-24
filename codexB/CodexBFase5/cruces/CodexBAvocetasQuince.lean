import CodexBAvocetasCertificado

/- Codex B · R646 · Avocetas. Los 45 plazos de la tabla de cuatro prefijos en la fila de las V se repiten al añadir seis bits. -/
namespace CodexBAvocetasQuince
open CodexBAvocetasCertificado CodexBAvocetasPreguntas
open CodexBTodasLasClasesEnCadaLinea (linea)
set_option maxHeartbeats 3200000

def indice (i : ℕ) : ℕ → ℕ
  | 0 => i
  | r+1 => 64 * indice i r + 28

def nivel (r : ℕ) := 4+6*r
def rama (i r : ℕ) := numero 8 18 (nivel r) (indice i r)

def datos : List (List ℕ) :=
  [[45,42,42], [66,69,17], [45,30,15], [67,65,60], [71,71,17],
   [18,14,14], [19,9,16], [68,68,21], [70,74,77], [62,62,19],
   [75,30,72], [13,12,18], [82,56,73], [54,54,54], [35,35,35]]

def plazo (i k : ℕ) := ((datos[i-1]?).getD [])[k]?.getD 0

def tabla := (List.range 15).all fun j =>
  (List.range 3).all fun k => prueba k (plazo (j+1) k) (rama (j+1) 0)

theorem control : tabla=true := by decide +kernel

theorem base {i k : ℕ} (p : 0 < i) (u : i≤15) (t : k<3) :
    prueba k (plazo i k) (rama i 0)=true := by
  have h := List.all_eq_true.mp control (i-1) (List.mem_range.mpr (by omega))
  have b := List.all_eq_true.mp h k (List.mem_range.mpr t)
  simpa only [Nat.sub_add_cancel p] using b

theorem valido {i : ℕ} (p : 0 < i) (u : i≤15) (r : ℕ) :
    0 < indice i r ∧ indice i r<2^(nivel r) := by
  induction r with
  | zero => exact ⟨p,show i<16 by omega⟩
  | succ r ih =>
    rw [indice,show nivel (r+1)=nivel r+6 by unfold nivel;omega,pow_add,show (2:ℕ)^6=64 by decide]
    omega

theorem copia_exacta (i r : ℕ) : rama i r = copia (6*r) (rama i 0) := by
  funext j
  induction r with
  | zero => simp [copia]
  | succ r ih =>
    have q : rama i (r+1) j = 64*rama i r j := by
      unfold rama numero linea
      rw [indice,show nivel (r+1)=nivel r+6 by unfold nivel;omega,pow_add,show (2:ℕ)^6=64 by decide]
      ring
    rw [q,ih]
    unfold copia
    rw [Nat.mul_succ,pow_add,show (2:ℕ)^6=64 by decide]
    ring

theorem exactos {i k : ℕ} (p : 0 < i) (u : i≤15) (t : k<3) (r h : ℕ) :
    Juntas k h (rama i r) ↔ 6*r+plazo i k≤h := by
  rw [copia_exacta,exacta (base p u t)]

end CodexBAvocetasQuince
#print axioms CodexBAvocetasQuince.control
#print axioms CodexBAvocetasQuince.base
#print axioms CodexBAvocetasQuince.valido
#print axioms CodexBAvocetasQuince.copia_exacta
#print axioms CodexBAvocetasQuince.exactos
