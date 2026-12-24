import CodexBAvocetasLaSumaDelReflejo

/- Codex B · R1103 · Avocetas. Para cada constante M se puede acotar cuántas veces la potencia de tres queda por debajo de M por dos a la altura. No se determina la última fecha. -/
namespace CodexBAvocetasLasAlturasDePocoCrecimiento
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasReflejo (menos retro vivo simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLevantarElReflejo (partir)
open CodexBAvocetasDosRazones (pocos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
attribute [local irreducible] CodexBAvocetasReflejo.retro CodexBAvocetasPesoReflejado.cuenta
variable {a b c d e h i j k l m n p q r s t u v w x y z H W L M N P : ℕ}
open Finset
open CodexBAvocetasLaSumaDelReflejo (razon saldo cota)

def bajas (M k d : ℕ) :=
  (range d).filter fun j=>3^cuenta j k≤M*2^j

theorem carga (h : 3^cuenta j k≤M*2^j) : 1≤(M : ℚ)*razon j k := by
  unfold razon
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast h

theorem suma (M k d : ℕ) :
    ((bajas M k d).card : ℚ)≤M*(∑ j ∈ range d, razon j k) := by
  calc
    _ = ∑ _j ∈ bajas M k d, (1:ℚ) := by simp
    _ ≤ ∑ j ∈ bajas M k d, (M:ℚ)*razon j k :=
      sum_le_sum fun _ b=>carga (mem_filter.mp b).2
    _ ≤ ∑ j ∈ range d, (M:ℚ)*razon j k :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;unfold razon;positivity)
    _ = _ := by rw [mul_sum]

theorem cuenta_bajas (h : 0<k) (g : 0<M) (d : ℕ) :
    (bajas M k d).card<M*(4*k-1) := by
  have v := (suma M k d).trans_lt (mul_lt_mul_of_pos_left (cota h d)
    (show 0<(M:ℚ) by exact_mod_cast g))
  exact_mod_cast (show ((bajas M k d).card:ℚ)<(M:ℚ)*((4*k-1:ℕ):ℚ) by
    rw [Nat.cast_sub (by omega : 1≤4*k),Nat.cast_mul,Nat.cast_one]
    exact v)

theorem mas (h : 0<k) (g : 0<M) :
    ∃ H, ∀ d≥H, M*2^d<3^cuenta d k := by
  by_contra! v
  have aumenta (m : ℕ) : ∃ n, m≤(bajas M k n).card := by
    induction m with
    | zero => exact ⟨0,by omega⟩
    | succ m ih =>
      obtain ⟨n,b⟩ := ih
      obtain ⟨d,l,r⟩ := v n
      have c : bajas M k n ⊆ bajas M k d :=
        filter_subset_filter _ (range_mono l)
      have a := b.trans (card_le_card c)
      have e : d ∉ bajas M k d := by simp [bajas]
      refine ⟨d+1,?_⟩
      rw [show bajas M k (d+1)=insert d (bajas M k d) by simp [bajas,range_add_one,filter_insert,r],
        card_insert_of_notMem e]
      omega
  obtain ⟨n,b⟩ := aumenta (M*(4*k-1))
  exact (cuenta_bajas h g n).not_ge b

end CodexBAvocetasLasAlturasDePocoCrecimiento
#print axioms CodexBAvocetasLasAlturasDePocoCrecimiento.carga
#print axioms CodexBAvocetasLasAlturasDePocoCrecimiento.suma
#print axioms CodexBAvocetasLasAlturasDePocoCrecimiento.cuenta_bajas
#print axioms CodexBAvocetasLasAlturasDePocoCrecimiento.mas
