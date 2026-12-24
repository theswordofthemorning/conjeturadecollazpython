import CodexBAvocetasLasExcepcionesDeUnPeriodoExacto

/- Codex B · R1406 · Avocetas. La misma premisa logarítmica de Rhin acota la distancia por exceso. -/
namespace CodexBAvocetasElOtroLadoDeLaCotaDeRhin
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasGanarPorLaPendiente (Domina producto)
open CodexBAvocetasTodoPrefijoDeUnRecord (firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Elegida Menor test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda raiz corta_menor)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence no_baja copia_menor)
open CodexBAvocetasElPrimerIndiceElegido (primero marca menos creciente positivo)
open CodexBAvocetasCuantoTiempoEsperaElPrimerIndice (umbral)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElSumandoDeLaColumna (ultimo par impar_ultimo)
open CodexBAvocetasLaPuntuacionDeCadaLlegada (puntos misma_fecha)
open CodexBAvocetasLaZonaDondeVencerExigeSerElegida (uniforme)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope valida crece)
open CodexBAvocetasUnIntervaloDeReunionesConUnMenor (borde inicial monotona)
open CodexBAvocetasElSufijoQuePagaElSumando (Paga sufijo)
open CodexBAvocetasTodoSufijoDeUnSocioMenorPierde (pierde comun)
open CodexBAvocetasElCocientePorEncimaDeLaPotenciaDeDos (Superior alta sobre proxima prueba escala)
open CodexBAvocetasDondeUnIndiceElegidoNoPuedePerder (fuerza basta)
open CodexBAvocetasElFactorMinimoPorLaDerecha (techo valida_sup crece_sup)
open CodexBAvocetasLasExcepcionesDeUnPeriodoExacto (derecho margen orden orden_max misma periodo)
open CodexBAvocetasLaHipotesisDeRhinParaElCorte (Rhin)

theorem exponente (h : 3≤m) : Nat.log 3 (2^m)+1<m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have a : 2^(3+k)<3^(2+k) := by
    rw [pow_add,pow_add]
    have v := Nat.pow_le_pow_left (by decide : 2≤3) k
    have p : 0<2^k := by positivity
    norm_num
    omega
  have b := Nat.log_lt_of_lt_pow (by positivity) a
  omega

theorem relaja (h : Rhin) (l : 128≤m) (b : r<m) (a : 2^m<3^r) :
    ((m:ℝ)^14)⁻¹≤Real.log ((3:ℝ)^r/(2:ℝ)^m) := by
  have e := h m r l b
  rw [abs_sub_comm,←Real.log_pow,←Real.log_pow,←Real.log_div (by positivity) (by positivity)] at e
  have g : (1:ℝ)<3^r/2^m := (one_lt_div (by positivity)).mpr (by exact_mod_cast a)
  rw [abs_of_pos (Real.log_pos g)] at e
  have c : (1:ℝ)≤m := by exact_mod_cast (by omega : 1≤m)
  have v : (m:ℝ)^(-(14:ℝ))≤(m:ℝ)^(-(133/10:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le c (by norm_num)
  rw [Real.rpow_neg (by positivity)] at v
  norm_cast at v
  simpa only [Nat.cast_pow] using v.trans e

theorem entera (h : Rhin) (l : 128≤m) (b : r<m) (a : 2^m<3^r) :
    2^m≤(3^r-2^m)*m^14 := by
  have p : 0<m := by omega
  have q := (relaja h l b a).trans (Real.log_le_sub_one_of_pos (by positivity))
  rw [div_sub_one (by positivity),le_div_iff₀ (by positivity)] at q
  have z : (2:ℝ)^m≤(3^r-(2:ℝ)^m)*(m:ℝ)^14 := by
    have t := mul_le_mul_of_nonneg_right q (by positivity : (0:ℝ)≤(m:ℝ)^14)
    rw [mul_right_comm,inv_mul_cancel₀ (by positivity),one_mul] at t
    exact t
  have g : ((2^m:ℕ):ℝ)≤(((3^r-2^m)*m^14:ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_sub a.le]
    push_cast
    exact z
  exact_mod_cast g

end CodexBAvocetasElOtroLadoDeLaCotaDeRhin
#print axioms CodexBAvocetasElOtroLadoDeLaCotaDeRhin.exponente
#print axioms CodexBAvocetasElOtroLadoDeLaCotaDeRhin.relaja
#print axioms CodexBAvocetasElOtroLadoDeLaCotaDeRhin.entera
