import CodexBAvocetasElBinomialSeRecuperaConRecords

/- Codex B · R1314 · Avocetas. Una elección explícita del margen con potencias de dos acotadas por un polinomio. -/
namespace CodexBAvocetasMargenLogaritmicoParaLosRecords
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

def gasto (d : ℕ) : ℕ := Nat.log 2 (2*(d+1)^4)+1
def margen (d : ℕ) : ℕ := 3*gasto d

theorem potencia (d : ℕ) : 2*(d+1)^4≤2^gasto d ∧ 2^gasto d≤4*(d+1)^4 := by
  constructor
  · exact (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le
  rw [gasto,pow_succ]
  have a := Nat.pow_log_le_self 2 (by positivity : 2*(d+1)^4≠0)
  omega

theorem vale (v : m≤d) : 2*(m+1)^4*3^margen d≤4^margen d := by
  have h := Nat.pow_le_pow_left (Nat.succ_le_succ v) 4
  have b := (Nat.mul_le_mul_left 2 h).trans (potencia d).1
  rw [margen,pow_mul,pow_mul]
  refine (Nat.mul_le_mul_right _ b).trans ?_
  rw [←mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

theorem coste (l : m≤d) (a : 2^m≤3^w) (p : 0<w) :
    m.choose w≤2*(m+1)*(w*(records (m+2*margen d)).card) :=
  aproxima a p (vale l)

end CodexBAvocetasMargenLogaritmicoParaLosRecords
#print axioms CodexBAvocetasMargenLogaritmicoParaLosRecords.potencia
#print axioms CodexBAvocetasMargenLogaritmicoParaLosRecords.vale
#print axioms CodexBAvocetasMargenLogaritmicoParaLosRecords.coste
