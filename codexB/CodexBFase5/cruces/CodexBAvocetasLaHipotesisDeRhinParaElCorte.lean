import CodexBAvocetasLaDistanciaEntreDosPotencias

/- Codex B · R1371 · Avocetas. Se explicita como hipótesis la especialización homogénea usada desde altura 128. -/
namespace CodexBAvocetasLaHipotesisDeRhinParaElCorte
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite ancho)
open CodexBAvocetasTrasladarLaParejaAlta (baja)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLosDosCocientesDeUnaVisita (sube corta)
open CodexBAvocetasLosCocientesDeLasCuatroRamas (partes)
open CodexBAvocetasLaPrimeraAlturaDeCadaResto (altura origen)
open CodexBAvocetasElPrecioDeCadaPesoMenor (cota)
open CodexBAvocetasElMaximoDeLasAlturasTernarias (pico nivel alcanza)
open CodexBAvocetasElResponsableTambienEsPregunta (Record)
open CodexBAvocetasGanarPorLaPendiente (Domina gana producto)
open CodexBAvocetasElMismoRecordEnTodasLasCopias (principal)
open CodexBAvocetasTodoPrefijoDeUnRecord (firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Elegida Menor abajo test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda arbol caracteriza)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence todas no_baja copia_menor)
open CodexBAvocetasElErrorDeUnaEntradaSinSocioMenor (acota)
open CodexBAvocetasElSaltoEnteroEntreDosPendientes (igual_salida)
open CodexBAvocetasLaFilaDeUnRecord (Intervalo transfiere pareja copia visita)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBIdentidad (shortcut)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLaDistanciaEntreDosPotencias (Brecha finita)

/- Especialización de G. Rhin (1987), p. 160, (7), también recogida
   en el expediente de Ocelotas. El artículo no se formaliza aquí. -/
def Rhin : Prop := ∀m r : ℕ, 128≤m → r<m →
    (m:ℝ)^(-(133/10:ℝ))≤|(m:ℝ)*Real.log 2-(r:ℝ)*Real.log 3|

theorem relaja (h : Rhin) (l : 128≤m) (a : 3^r<2^m) :
    ((m:ℝ)^14)⁻¹≤Real.log ((2:ℝ)^m/(3:ℝ)^r) := by
  have b : r<m := by
    by_contra! v
    exact a.not_ge ((Nat.pow_le_pow_left (by decide : 2≤3) m).trans
      (Nat.pow_le_pow_right (by decide) v))
  have e := h m r l b
  rw [←Real.log_pow,←Real.log_pow,←Real.log_div (by positivity) (by positivity)] at e
  have g : (1:ℝ)<2^m/3^r := (one_lt_div (by positivity)).mpr (by exact_mod_cast a)
  rw [abs_of_pos (Real.log_pos g)] at e
  have c : (1:ℝ)≤m := by exact_mod_cast (by omega : 1≤m)
  have v : (m:ℝ)^(-(14:ℝ))≤(m:ℝ)^(-(133/10:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le c (by norm_num)
  rw [Real.rpow_neg (by positivity)] at v
  norm_cast at v
  simpa only [Nat.cast_pow] using v.trans e

theorem entera (h : Rhin) (l : 128≤m) (a : 3^r<2^m) :
    3^r≤(2^m-3^r)*m^14 := by
  have p : 0<m := by omega
  have q := (relaja h l a).trans (Real.log_le_sub_one_of_pos (by positivity))
  rw [div_sub_one (by positivity),le_div_iff₀ (by positivity)] at q
  have b : (3:ℝ)^r≤(2^m-(3:ℝ)^r)*(m:ℝ)^14 := by
    have t := mul_le_mul_of_nonneg_right q (by positivity : (0:ℝ)≤(m:ℝ)^14)
    rw [mul_right_comm,inv_mul_cancel₀ (by positivity),one_mul] at t
    exact t
  have g : ((3^r:ℕ):ℝ)≤(((2^m-3^r)*m^14:ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_sub a.le]
    push_cast
    exact b
  exact_mod_cast g

end CodexBAvocetasLaHipotesisDeRhinParaElCorte
#print axioms CodexBAvocetasLaHipotesisDeRhinParaElCorte.relaja
#print axioms CodexBAvocetasLaHipotesisDeRhinParaElCorte.entera
