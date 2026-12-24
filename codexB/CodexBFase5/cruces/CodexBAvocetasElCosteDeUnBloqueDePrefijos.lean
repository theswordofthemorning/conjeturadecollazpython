import CodexBAvocetasUnaRuedaParaLasDosDistancias

/- Codex B · R1615 · Avocetas. Girar la tabla alrededor del inverso máximo da una cota de la suma válida para cualquier tramo de prefijos firmes. -/
namespace CodexBAvocetasElCosteDeUnBloqueDePrefijos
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

def acumula (Q B : ℕ) : ℕ → ℕ
| 0 => 0
| t+1 => acumula Q B t+tabla Q B t

theorem cuenta (Q B t : ℕ) :
    (acumula Q B t:ℚ)=∑i ∈ range t,(tabla Q B i:ℚ) := by
  induction t with
  | zero => simp [acumula]
  | succ t ih => rw [acumula,Nat.cast_add,ih,sum_range_succ]

theorem bloque (b : 0<B) (h : Previa d n) (l : m+B≤d) (Q : ℕ) :
    (Q:ℚ)*(∑i ∈ range B,inversa (m+i) n)≤(acumula Q B B:ℚ) := by
  obtain ⟨p,tp,v⟩ := exists_max_image (range B) (fun i=>inversa (m+i) n) (nonempty_range_iff.mpr b.ne')
  have hp := mem_range.mp tp
  have g : Set.InjOn (lugar B p) ↑(range B) :=
    fun _ r _ s=>unica hp (mem_range.mp r) (mem_range.mp s)
  have c : image (lugar B p) (range B)⊆range B := by
    intro j t
    obtain ⟨i,a,rfl⟩ := mem_image.mp t
    exact mem_range.mpr (cabe hp (mem_range.mp a))
  rw [Finset.mul_sum,cuenta]
  calc
    _ ≤ ∑i ∈ range B,(tabla Q B (lugar B p i):ℚ) :=
      sum_le_sum fun i t=>precio hp (v i t) (acota h (by omega)) Q
    _ = ∑j ∈ image (lugar B p) (range B),(tabla Q B j:ℚ) := by rw [sum_image g]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg c (fun _ _ _=>Nat.cast_nonneg _)

end CodexBAvocetasElCosteDeUnBloqueDePrefijos
#print axioms CodexBAvocetasElCosteDeUnBloqueDePrefijos.cuenta
#print axioms CodexBAvocetasElCosteDeUnBloqueDePrefijos.bloque
