import CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion

/- Codex B · R1350 · Avocetas. Se descuenta a cada recíproco la contribución de la frontera para evitar contar dos veces una visita. -/
namespace CodexBAvocetasRestarLaFronteraDelAnillo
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
open CodexBAvocetasDosSumandosParaLaImagen (pesadas destinos corte todos)
open CodexBAvocetasLasDosRazonesDeLaImagen (poco alto)
open CodexBAvocetasCuantasSalidasPuedeTenerUnPiso (razon imagen)
open CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion (Libre fechas visita conteo mas)

noncomputable def parcial (n k d : ℕ) : ℝ :=
  ∑j∈fechas n k d,1/(iterar j n:ℝ)

noncomputable def ajuste (n k d : ℕ) : ℝ := parcial n k d-((fechas n k d).card:ℝ)/2^d

theorem anillo (n k d : ℕ) :
    parcial n k (d+1)≤parcial n k d+
      (((fechas n k (d+1)).card:ℝ)-(fechas n k d).card)/2^d := by
  let A := fechas n k d
  let B := fechas n k (d+1)
  have l : A⊆B := mas ..
  have b : ∀j∈B \ A, 1/(iterar j n:ℝ)≤1/2^d := by
    intro j h
    obtain ⟨p,g⟩ := mem_sdiff.mp h
    have u := (mem_filter.mp p).1
    have v : 2^d≤ iterar j n := le_of_not_gt (fun a=>g (mem_filter.mpr ⟨u,a⟩))
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast v)
  have c := sum_le_sum b
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset l,Nat.cast_sub (card_le_card l),
    ←mul_div_assoc,mul_one] at c
  have a := add_le_add_left c (∑i∈A,1/(iterar i n:ℝ))
  rw [Finset.sum_sdiff l,add_comm] at a
  exact a

theorem paso (h : Libre n) (k d : ℕ) :
    ajuste n k (d+1)≤ajuste n k d+razon (d+1) := by
  have a := anillo n k d
  have b := conteo h k (d+1)
  unfold ajuste
  rw [pow_succ,div_mul_eq_div_div]
  rw [pow_succ,div_mul_eq_div_div] at b
  rw [sub_div] at a
  linarith

end CodexBAvocetasRestarLaFronteraDelAnillo
#print axioms CodexBAvocetasRestarLaFronteraDelAnillo.anillo
#print axioms CodexBAvocetasRestarLaFronteraDelAnillo.paso
