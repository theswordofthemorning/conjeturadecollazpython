import CodexBAvocetasElPeriodoDesdeLaPrimeraColumnaPositiva

/- Codex B · R1612 · Avocetas. El coste en la entrada de todas las sumas de unos se expresa exactamente como una suma de pendientes inversas con los dos extremos. -/
namespace CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}

def inversa (j n : ℕ) : ℚ := (2:ℚ)^j/3^peso j n
def coste (j n : ℕ) : ℚ := (extra j n:ℚ)/3^peso j n

theorem positiva (j n : ℕ) : 0< inversa j n := by unfold inversa;positivity

theorem acota (h : Previa d n) (t : j<d) : inversa j n≤1 := by
  rw [inversa,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast h j t

theorem paso (j n : ℕ) :
    4*coste (j+1) n+inversa (j+1) n=4*coste j n+2*inversa j n := by
  unfold coste inversa
  rw [extra,partes,pow_succ]
  rcases Nat.mod_two_eq_zero_or_one (iterar j n) with h|h
  · rw [h,ite_eq_left rfl,add_zero]
    ring
  rw [h,ite_eq_right (by decide : (1:ℕ)≠0),pow_succ]
  push_cast
  ring

theorem suma (d n : ℕ) :
    4*coste d n+inversa d n=1+∑j ∈ range d,inversa j n := by
  induction d with
  | zero => simp [coste,inversa,extra,peso]
  | succ d ih =>
    rw [paso,sum_range_succ,←add_assoc,←ih]
    ring

theorem estricto (h : Previa d n) :
    4*coste d n<1+(d:ℚ) := by
  have u : ∑j ∈ range d,inversa j n≤(d:ℚ) := by
    simpa using (Finset.sum_le_sum (s:=range d) fun _ t=>acota h (mem_range.mp t))
  exact (lt_add_of_pos_right _ (positiva d n)).trans_le
    ((suma d n).trans_le (add_le_add le_rfl u))

end CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria
#print axioms CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.positiva
#print axioms CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.acota
#print axioms CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.paso
#print axioms CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.suma
#print axioms CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.estricto
