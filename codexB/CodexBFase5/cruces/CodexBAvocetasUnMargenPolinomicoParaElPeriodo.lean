import CodexBAvocetasElOtroLadoDeLaCotaDeRhin

/- Codex B · R1407 · Avocetas. Bajo Rhin las excepciones al período de longitud dos a la altura sólo pueden encontrarse en una franja polinómica. -/
namespace CodexBAvocetasUnMargenPolinomicoParaElPeriodo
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
open CodexBAvocetasElOtroLadoDeLaCotaDeRhin (exponente entera)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem tabla : techo 127=479 := by decide +kernel

theorem larga (h : Rhin) (l : 128≤m) :
    (m^14+1)*2^m≤m^14*alta m := by
  have t := entera h l (exponente (by omega)) (sobre m)
  change 2^m≤(alta m-2^m)*m^14 at t
  rw [mul_comm _ (m^14),Nat.mul_sub] at t
  rw [add_mul,one_mul]
  have v : 0<2^m := by positivity
  omega

theorem grado (h : Rhin) (p : 2≤d) : techo d≤d^14 := by
  apply (CodexBAvocetasElFactorMinimoPorLaDerecha.minimo ..).mpr
  apply prueba.mpr
  intro m l
  apply CodexBAvocetasElFactorMinimoPorLaDerecha.division.mp
  rcases lt_or_ge m 128 with u|u
  · have a := prueba.mp (valida_sup 127) m (by omega)
    have b := CodexBAvocetasElFactorMinimoPorLaDerecha.division.mpr a
    rw [tabla] at b
    exact b.trans ((by decide : 479≤2^14).trans (Nat.pow_le_pow_left p _))
  exact (CodexBAvocetasElFactorMinimoPorLaDerecha.division.mpr (larga h u)).trans
    (Nat.pow_le_pow_left l _)

theorem longitud (h : Rhin) (d : ℕ) : 3*margen d≤d^15 := by
  rw [margen,mul_max_of_nonneg _ _ (by decide : 0≤(3:ℕ)),max_le_iff]
  refine ⟨CodexBAvocetasUnaBusquedaPolinomicaEnLaAltura.longitud h d,?_⟩
  by_cases a : 2≤d
  · rw [derecho,pow_succ]
    exact (Nat.mul_div_le ..).trans (Nat.mul_le_mul (grado h a) (Nat.sub_le ..))
  rw [derecho,show d-3=0 by omega,mul_zero,Nat.zero_div,mul_zero]
  exact Nat.zero_le _

theorem desde (h : Rhin) (t : d^15<3*n) : Vence d n ↔ Elegida d n :=
  misma (Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (longitud h d) t))

end CodexBAvocetasUnMargenPolinomicoParaElPeriodo
#print axioms CodexBAvocetasUnMargenPolinomicoParaElPeriodo.tabla
#print axioms CodexBAvocetasUnMargenPolinomicoParaElPeriodo.larga
#print axioms CodexBAvocetasUnMargenPolinomicoParaElPeriodo.grado
#print axioms CodexBAvocetasUnMargenPolinomicoParaElPeriodo.longitud
#print axioms CodexBAvocetasUnMargenPolinomicoParaElPeriodo.desde
