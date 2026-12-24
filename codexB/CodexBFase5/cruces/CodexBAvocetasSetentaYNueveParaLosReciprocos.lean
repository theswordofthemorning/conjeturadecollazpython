import CodexBAvocetasRestarLaFronteraDelAnillo

/- Codex B · R1351 · Avocetas. Toda órbita positiva sin repetición tiene suma de recíprocos a lo sumo setenta y nueve. -/
namespace CodexBAvocetasSetentaYNueveParaLosReciprocos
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
open CodexBAvocetasRestarLaFronteraDelAnillo (parcial ajuste paso)

theorem reserva (p : 0<n) (v : Libre n) (k d : ℕ) :
    ajuste n k d+29*(29/30:ℝ)^d+50*(50/51:ℝ)^d≤79 := by
  induction d with
  | zero =>
    have a : fechas n k 0=∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro j t
      have b := (mem_filter.mp t).2
      have := BasesPadres.positivo j n p
      rw [pow_zero] at b
      omega
    norm_num [ajuste,parcial,a]
  | succ d ih =>
    have b := paso v k d
    rw [razon,pow_succ,pow_succ] at b
    rw [pow_succ,pow_succ]
    linarith

theorem anillos (p : 0<n) (v : Libre n) (k d : ℕ) : parcial n k d≤79 := by
  have q := reserva p v k d
  have b := conteo v k d
  unfold ajuste at q
  unfold razon at b
  have a : 0<(29/30:ℝ)^d := by positivity
  have c : 0<(50/51:ℝ)^d := by positivity
  linarith

theorem total (p : 0<n) (v : Libre n) (k : ℕ) :
    (∑j∈range k,1/(iterar j n:ℝ))≤79 := by
  let d := (range k).sup (fun j=>iterar j n)
  have g : fechas n k d=range k := by
    apply filter_true_of_mem
    intro i h
    exact lt_of_le_of_lt (show iterar i n≤d from le_sup
      (f:=fun j=>iterar j n) h) Nat.lt_two_pow_self
  have a := anillos p v k d
  rwa [parcial,g] at a

end CodexBAvocetasSetentaYNueveParaLosReciprocos
#print axioms CodexBAvocetasSetentaYNueveParaLosReciprocos.reserva
#print axioms CodexBAvocetasSetentaYNueveParaLosReciprocos.anillos
#print axioms CodexBAvocetasSetentaYNueveParaLosReciprocos.total
