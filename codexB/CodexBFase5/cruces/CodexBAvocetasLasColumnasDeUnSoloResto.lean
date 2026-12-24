import CodexBAvocetasTodoRestoEnCadaAlturaGrande

/- Codex B · R983 · Avocetas. Se generan las comparaciones de un único prefijo por grupos. El resto al dividir por 3 elevado a l se calcula dividiendo entre dos en cada escala. -/
namespace CodexBAvocetasLasColumnasDeUnSoloResto
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBAvocetasElCambioQueSeElige (par interior activa)
open CodexBAvocetasLaVueltaExactaDeLaDistinta (vuelta inversa)
open CodexBAvocetasElRestoQueSobrevive (En Viva)
open CodexBAvocetasTodoRestoEnCadaAlturaGrande (simultaneas)
open CodexBAvocetasDosComparacionesFijas (pareja dos tablero dos_pisos)
open CodexBAvocetasElAmarreHastaVeinteVecesD (criterio)
open CodexBAvocetasUnaCadenaEnCadaAltura (excluye)
open CodexBAvocetasPreguntas (marca conserva)
open CodexBAvocetasCertificado (lectura)
open IgualdadIdentitaria (Collatz)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b c d r i j k l m n B D w s t q : ℕ}

def residuo (a l s : ℕ) := vuelta (3^l) a s%3^l

def columna (a l t j i : ℕ) :=
  3^(t-j)*(residuo a l (t-j)+i*3^l)

theorem resto (a l s : ℕ) : 2^s*residuo a l s≡a [MOD 3^l] := by
  have h : residuo a l s≡vuelta (3^l) a s [MOD 3^l] := by
    unfold residuo Nat.ModEq
    rw [Nat.mod_mod]
  exact (h.mul_left _).trans ((inversa (impar_D _) a s).of_mul_left 3)

theorem unico (d : 2^s*x≡a [MOD 3^l]) : x%3^l=residuo a l s := by
  have b := (d.trans (resto a l s).symm).cancel_left_of_coprime (dos_potencias _ _)
  have u : residuo a l s<3^l := Nat.mod_lt _ (by positivity)
  exact (show x%3^l=residuo a l s%3^l from b).trans (Nat.mod_eq_of_lt u)

theorem unidad (v : 0<l) (p : a%3≠0) (s i : ℕ) :
    (residuo a l s+i*3^l)%3≠0 := by
  have m : 3∣3^l := dvd_pow_self _ v.ne'
  have h : 2^s*residuo a l s%3=a%3 := (resto a l s).of_dvd m
  intro e
  have b := Nat.dvd_of_mod_eq_zero e
  have r : 3∣residuo a l s := by have := dvd_mul_of_dvd_right m i;omega
  exact p (h.symm.trans (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right r _)))

theorem cabe (v : 0<l) (p : a%3≠0) (u : j≤t) (b : i<2*3^j) :
    0<columna a l t j i ∧ columna a l t j i<2*3^(l+t) := by
  have x := unidad v p (t-j) i
  have h : residuo a l (t-j)<3^l := Nat.mod_lt _ (by positivity)
  have c := Nat.mul_le_mul_right (3^l) b
  unfold columna
  constructor
  · exact Nat.mul_pos (by positivity) (by omega)
  have d : residuo a l (t-j)+i*3^l<2*3^j*3^l := by rw [Nat.succ_mul] at c;omega
  apply (Nat.mul_lt_mul_of_pos_left d (by positivity : 0<3^(t-j))).trans_eq
  rw [show l+t=(t-j)+j+l by omega,pow_add,pow_add]
  ring

end CodexBAvocetasLasColumnasDeUnSoloResto
#print axioms CodexBAvocetasLasColumnasDeUnSoloResto.resto
#print axioms CodexBAvocetasLasColumnasDeUnSoloResto.unico
#print axioms CodexBAvocetasLasColumnasDeUnSoloResto.unidad
#print axioms CodexBAvocetasLasColumnasDeUnSoloResto.cabe
