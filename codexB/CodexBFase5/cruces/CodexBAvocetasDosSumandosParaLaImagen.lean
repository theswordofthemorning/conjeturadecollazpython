import CodexBAvocetasCollatzSoloConLasFilasDeLosRecords

/- Codex B · R1346 · Avocetas. El número de destinos de un piso se controla por las salidas de poco peso y las entradas de peso alto. -/
namespace CodexBAvocetasDosSumandosParaLaImagen
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLaSumaSegunElPesoBinario (indice valor dos)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasGanarPorLaPendiente (Domina)
open CodexBAvocetasTodoPrefijoDeUnRecord (firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Menor Elegida test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda arbol caracteriza)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}

def pesadas (d : ℕ) : Finset ℕ :=
  (range (2^d)).filter fun i=>3*d≤5*peso d i

def destinos (d : ℕ) := (range (2^d)).image (iterar d)

theorem corte (d : ℕ) :
    (destinos d).card≤3^(3*d/5)+(pesadas d).card := by
  have t : destinos d⊆range (3^(3*d/5)) ∪ (pesadas d).image (iterar d) := by
    intro y a
    obtain ⟨i,h,rfl⟩ := mem_image.mp a
    by_cases p : 3*d≤5*peso d i
    · exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨h,p⟩,rfl⟩)
    have f : Firma d i (peso d i) (iterar d i) := ⟨mem_range.mp h,rfl,rfl⟩
    have b : peso d i≤3*d/5 := by omega
    exact mem_union_left _ (mem_range.mpr ((limite f).trans_le
      (Nat.pow_le_pow_right (by decide) b)))
  have r := (card_le_card t).trans (card_union_le ..)
  rw [card_range] at r
  exact r.trans (Nat.add_le_add_left card_image_le _)

theorem todos (d : ℕ) :
    ∑i∈range (2^d),indice 3 2 d i=5^d := by
  induction d with
  | zero => simp [indice,valor,peso]
  | succ d ih =>
    rw [pow_succ 2 d,mul_two,sum_range_add,←sum_add_distrib]
    simp_rw [dos]
    rw [←Finset.mul_sum,ih,pow_succ']

end CodexBAvocetasDosSumandosParaLaImagen
#print axioms CodexBAvocetasDosSumandosParaLaImagen.corte
#print axioms CodexBAvocetasDosSumandosParaLaImagen.todos
