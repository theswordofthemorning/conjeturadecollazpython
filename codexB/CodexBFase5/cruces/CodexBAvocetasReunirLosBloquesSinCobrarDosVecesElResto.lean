import CodexBAvocetasElCosteDeUnBloqueDePrefijos

/- Codex B · R1616 · Avocetas. Un bloque con menor coste medio sirve para todos los largos. Sólo se cobra la diferencia de las dos tasas en el resto más corto que el bloque. -/
namespace CodexBAvocetasReunirLosBloquesSinCobrarDosVecesElResto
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
open CodexBAvocetasUnaRuedaParaLasDosDistancias (pago tabla lugar cabe unica precio)
open CodexBAvocetasElCosteDeUnBloqueDePrefijos (acumula bloque)

def Cobro (Q A E : ℕ) := ∀d n,Previa d n →
    (Q:ℚ)*(∑j ∈ range d,inversa j n)≤((A*d+E:ℕ):ℚ)

theorem inicio (Q : ℕ) : Cobro Q Q 0 := by
  intro d n h
  have u : ∑j ∈ range d,inversa j n≤(d:ℚ) := by
    simpa using (Finset.sum_le_sum (s:=range d) fun _ t=>acota h (mem_range.mp t))
  simpa using mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℚ) Q)

theorem baja (h : Cobro Q A E) (t : 0<B)
    (v : acumula Q B B≤C*B) (a : E+(A-C)*(B-1)≤F) : Cobro Q C F := by
  intro d n z
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases lt_or_ge d B with l|l
    · have b : (A-C)*d≤(A-C)*(B-1) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.sub_mul] at b
      exact (h d n z).trans (Nat.cast_le.mpr (by omega))
    obtain ⟨j,r⟩ := Nat.exists_eq_add_of_le l
    rw [add_comm] at r
    subst d
    have u := ih j (by omega) (fun i w=>z i (by omega))
    have b := (bloque t z (show j+B≤j+B from le_rfl) Q).trans (Nat.cast_le.mpr v)
    rw [sum_range_add,mul_add]
    refine (add_le_add u b).trans_eq ?_
    push_cast
    ring

theorem coste_total (t : Cobro Q A E) (p : 0<Q) (v : Previa d n) :
    4*Q*extra d n<(Q+A*d+E)*3^peso d n := by
  have h := t d n v
  have l : (4:ℚ)*coste d n<1+∑j ∈ range d,inversa j n :=
    (lt_add_of_pos_right _ (positiva ..)).trans_eq (suma d n)
  have w := mul_lt_mul_of_pos_left l (by exact_mod_cast p : (0:ℚ)<Q)
  rw [mul_add,mul_one] at w
  have r := w.trans_le (add_le_add le_rfl h)
  rw [coste,←mul_div_assoc,←mul_div_assoc,div_lt_iff₀ (by positivity),
    ←mul_assoc,mul_comm (Q:ℚ) 4] at r
  rw [add_assoc Q]
  exact_mod_cast r

end CodexBAvocetasReunirLosBloquesSinCobrarDosVecesElResto
#print axioms CodexBAvocetasReunirLosBloquesSinCobrarDosVecesElResto.inicio
#print axioms CodexBAvocetasReunirLosBloquesSinCobrarDosVecesElResto.baja
#print axioms CodexBAvocetasReunirLosBloquesSinCobrarDosVecesElResto.coste_total
