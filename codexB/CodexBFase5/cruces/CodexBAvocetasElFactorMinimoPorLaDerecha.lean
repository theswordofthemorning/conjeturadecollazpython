import CodexBAvocetasDondeUnIndiceElegidoNoPuedePerder

/- Codex B · R1404 · Avocetas. Un segundo cociente entero es la menor constante común para los multiplicadores inferiores. -/
namespace CodexBAvocetasElFactorMinimoPorLaDerecha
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

def factor (m : ℕ) := (alta m-1)/(alta m-2^m)

def techo : ℕ → ℕ
| 0 => 1
| d+1 => max (techo d) (factor (d+1))

theorem division : factor m≤q ↔ (q+1)*2^m≤q*alta m := by
  have b := sobre m
  have v : 0<2^m := by positivity
  have a : 0<alta m-2^m := by omega
  rw [factor,←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul a,Nat.succ_eq_add_one,
      Nat.mul_sub,Nat.add_mul q 1 (alta m),one_mul]
  omega

theorem minimo (d q : ℕ) : techo d≤q ↔ Superior d q := by
  induction d with
  | zero =>
    rw [techo,show 1=factor 0 by decide,division,prueba]
    refine ⟨fun h m t=>?_,fun h=>h 0 le_rfl⟩
    rwa [show m=0 by omega]
  | succ d ih =>
    rw [techo,max_le_iff,ih,division,prueba,prueba]
    refine ⟨fun h m l=>?_,fun h=>⟨fun m l=>h m (by omega),h _ le_rfl⟩⟩
    rcases eq_or_lt_of_le l with r|r
    · subst m;exact h.2
    exact h.1 m (by omega)

theorem valida_sup (d : ℕ) : Superior d (techo d) := (minimo d _).mp le_rfl

theorem crece_sup : Monotone techo :=
  fun _ e l=>(minimo ..).mpr fun m t=>(valida_sup e) m (t.trans l)

end CodexBAvocetasElFactorMinimoPorLaDerecha
#print axioms CodexBAvocetasElFactorMinimoPorLaDerecha.division
#print axioms CodexBAvocetasElFactorMinimoPorLaDerecha.minimo
#print axioms CodexBAvocetasElFactorMinimoPorLaDerecha.valida_sup
#print axioms CodexBAvocetasElFactorMinimoPorLaDerecha.crece_sup
