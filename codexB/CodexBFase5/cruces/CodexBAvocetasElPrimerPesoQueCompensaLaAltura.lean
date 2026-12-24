import CodexBAvocetasMargenLogaritmicoParaLosRecords

/- Codex B · R1315 · Avocetas. El peso crítico crece de cero en uno y se mantiene entre dos rectas racionales. -/
namespace CodexBAvocetasElPrimerPesoQueCompensaLaAltura
open Salidas (T iterar)
open Reinicios (peso)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite ancho)
open CodexBAvocetasLasFirmasNuevasQueResisten (Dificil testigo)
open CodexBAvocetasCuantasParejasHayEnLaLista (preguntas nuevas exacta)
open CodexBAvocetasLasListasQueSeCuentan (records pendientes cotas conserva)
open CodexBAvocetasLasDosContribucionesAUnPeso (pesados miembro)
open CodexBAvocetasCuantasPalabrasTienenCadaPeso (binomial)
open CodexBAvocetasElPrecioDeQuitarUnaFecha (proporcion)
open CodexBAvocetasElBinomialSeRecuperaConRecords (aproxima)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasMargenLogaritmicoParaLosRecords (gasto margen potencia vale coste)

def umbral (d : ℕ) := Nat.clog 3 (2^d)
def central (d : ℕ) := d.choose (umbral d)

theorem ley (d w : ℕ) : umbral d≤w ↔ 2^d≤3^w := Nat.clog_le_iff_le_pow (by decide)

theorem suficiente (d : ℕ) : 2^d≤3^umbral d := (ley ..).mp le_rfl

theorem piso (d : ℕ) : 5*d≤8*umbral d := proporcion (suficiente d)

theorem techo (d : ℕ) : 3*umbral d≤2*d+2 := by
  let w := (2*d+2)/3
  have b : 2^d≤3^w := by
    by_contra! h
    have a := Nat.pow_lt_pow_left h (by decide : 3≠0)
    rw [←pow_mul,←pow_mul,mul_comm w,mul_comm d 3] at a
    have t : (2^3)^d≤(3^2)^d := Nat.pow_le_pow_left (by decide) _
    rw [←pow_mul,←pow_mul] at t
    have v : 2*d≤3*w := by unfold w;omega
    exact a.not_ge (t.trans (Nat.pow_le_pow_right (by decide) v))
  have c := (ley ..).mpr b
  unfold w at c
  omega

theorem posible (d : ℕ) : umbral d≤d :=
  (ley ..).mpr (Nat.pow_le_pow_left (by decide) _)

theorem positivo (d : ℕ) : 0<central d := Nat.choose_pos (posible d)

theorem sube (d : ℕ) : umbral (d+1)=umbral d ∨ umbral (d+1)=umbral d+1 := by
  have a : umbral d≤umbral (d+1) := (ley ..).mpr
    ((Nat.pow_le_pow_right (by decide) (Nat.le_succ d)).trans (suficiente (d+1)))
  have b : umbral (d+1)≤umbral d+1 := by
    rw [ley,pow_succ,pow_succ]
    exact Nat.mul_le_mul (suficiente d) (by decide)
  omega

end CodexBAvocetasElPrimerPesoQueCompensaLaAltura
#print axioms CodexBAvocetasElPrimerPesoQueCompensaLaAltura.ley
#print axioms CodexBAvocetasElPrimerPesoQueCompensaLaAltura.suficiente
#print axioms CodexBAvocetasElPrimerPesoQueCompensaLaAltura.piso
#print axioms CodexBAvocetasElPrimerPesoQueCompensaLaAltura.techo
#print axioms CodexBAvocetasElPrimerPesoQueCompensaLaAltura.posible
#print axioms CodexBAvocetasElPrimerPesoQueCompensaLaAltura.positivo
#print axioms CodexBAvocetasElPrimerPesoQueCompensaLaAltura.sube
