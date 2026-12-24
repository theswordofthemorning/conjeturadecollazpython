import CodexBAvocetasElBordeReducidoDeLasDosPreguntas

/- Codex B · R1623 · Avocetas. Los primeros exponentes de tres que alcanzan a cada potencia de dos se realizan simultáneamente por una sola palabra de paridades de cualquier largo. -/
namespace CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva acota suma estricto)
open CodexBAvocetasLasDosDistanciasAlMayorInverso (arriba abajo posterior anterior)
open CodexBAvocetasUnirDosPalabrasDeParidades (junta arma inicial conjunto)
open CodexBAvocetasElErrorDeLosPrimerosBits (iguales)
open CodexBAvocetasSepararDosPalabrasDeParidades (cancela)

def minimo (j : ℕ) := Nat.clog 3 (2^j)
def Ras (d n : ℕ) := ∀j≤d,peso j n=minimo j

theorem piso (j : ℕ) : 2^j≤3^minimo j :=
  Nat.le_pow_clog (by decide) _

theorem limite (h : Previa d n) (t : j<d) : minimo j≤peso j n :=
  Nat.clog_le_of_le_pow (h j t)

theorem siguiente (j : ℕ) :
    minimo j≤minimo (j+1) ∧ minimo (j+1)≤minimo j+1 := by
  refine ⟨Nat.clog_mono_right _ (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  apply Nat.clog_le_of_le_pow
  rw [pow_succ,pow_succ]
  exact Nat.mul_le_mul (piso j) (by decide)

theorem una (t : b≤1) : peso 1 b=b := by
  rw [partes]
  simp [peso,iterar,Nat.mod_eq_of_lt (show b<2 by omega)]

theorem existe (d : ℕ) : ∃n<2^d,Ras d n := by
  induction d with
  | zero =>
    refine ⟨0,by decide,?_⟩
    intro j l
    rw [show j=0 by omega]
    decide +kernel
  | succ d ih =>
    obtain ⟨n,_,h⟩ := ih
    obtain ⟨p,q⟩ := siguiente d
    let b := minimo (d+1)-minimo d
    refine ⟨junta d 1 n b,(arma ..).1,?_⟩
    intro j l
    rcases le_or_gt j d with t|t
    · exact (inicial t ..).trans (h j t)
    rw [show j=d+1 by omega,conjunto,una (by unfold b;omega),h d le_rfl]
    exact Nat.add_sub_of_le p

end CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo
#print axioms CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo.piso
#print axioms CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo.limite
#print axioms CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo.siguiente
#print axioms CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo.una
#print axioms CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo.existe
