import CodexBAvocetasElCocientePorEncimaDeLaPotenciaDeDos

/- Codex B · R1403 · Avocetas. La cota superior elimina la necesidad de suponer una copia alta al excluir socios menores. -/
namespace CodexBAvocetasDondeUnIndiceElegidoNoPuedePerder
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

theorem fuerza (p : Superior d q) (h : Elegida d n) (l : k≤d) (r : x<n)
    (e : iterar k x=iterar d n) : 3*n≤q*(peso k x-3) := by
  obtain ⟨j,z,a⟩ := sufijo k x
  have t := escala p (a.tiempo.trans l) (pierde h l r e a)
  have b := (comun e a).trans (Nat.mul_le_mul_left _
    (by omega : 3*x+peso k x≤3*n+(peso k x-3)))
  exact CodexBAvocetasElCosteDePerderSinUnSocioMenor.cancela (by positivity) t b

theorem basta (p : Superior d q) (h : Elegida d n)
    (b : q*(d-3)<3*n) : Vence d n := by
  intro k t x e
  by_contra! r
  have c := Nat.mul_le_mul_left q (Nat.sub_le_sub_right ((pocos k x).trans t) 3)
  exact b.not_ge ((fuerza p h t r e).trans c)

end CodexBAvocetasDondeUnIndiceElegidoNoPuedePerder
#print axioms CodexBAvocetasDondeUnIndiceElegidoNoPuedePerder.fuerza
#print axioms CodexBAvocetasDondeUnIndiceElegidoNoPuedePerder.basta
