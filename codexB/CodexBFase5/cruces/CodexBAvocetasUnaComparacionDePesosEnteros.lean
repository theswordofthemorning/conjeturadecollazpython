import CodexBAvocetasUnicamenteLasLlegadasVivas

/- Codex B · R1386 · Avocetas. Sólo se necesita el umbral entero para la diferencia de fechas, y el origen para desempatar en la misma fecha. -/
namespace CodexBAvocetasUnaComparacionDePesosEnteros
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
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa previa tercios origen)
open CodexBAvocetasLosRivalesQuePuedenGanar (cerca radio)
open CodexBAvocetasUnConcursoEnUnIntervaloFinito (Caja reduce inicio desempata)
open CodexBAvocetasUnaFranjaDeUnTercioDelPeso (exacta lectura comun)
open CodexBAvocetasLaVentajaDeUnPesoMenor (estricto)
open CodexBAvocetasLaPuntuacionDeCadaLlegada (puntos ahora escala misma_fecha)
open CodexBAvocetasElMejorDeUnDestinoHastaHoy (Llega Mejor elige conserva)

def umbralImpar (m : ℕ) := Nat.log 3 (2^m-1)+1

theorem umbral_suma (p : 0<m) :
    umbralImpar m≤r ↔ 2^m≤3^r := by
  have a := Nat.lt_two_pow_self (n:=m)
  have q : 2^m-1≠0 := by omega
  rw [umbralImpar,←Nat.lt_iff_add_one_le]
  have b := Nat.le_log_iff_pow_le (by decide : 1<3) q (x:=r)
  omega

theorem previo (l : k<d) : puntos d k x≤puntos d d n ↔
    peso k x+umbralImpar (d-k)≤peso d n := by
  rw [ahora,puntos]
  constructor
  · intro h
    have a := (Nat.le_mul_of_pos_right _ (by positivity : 0<2^(d-k))).trans h
    have c := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp a
    have b : 2^(d-k)≤3^(peso d n-peso k x) := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^peso k x)
      rwa [←pow_add,Nat.add_sub_of_le c]
    have t := (umbral_suma (by omega : 0<d-k)).mpr b
    omega
  intro h
  have t := (umbral_suma (by omega : 0<d-k)).mp
    (by omega : umbralImpar (d-k)≤peso d n-peso k x)
  have a := Nat.mul_le_mul_left (3^peso k x) t
  rwa [←pow_add,Nat.add_sub_of_le (by omega : peso k x≤peso d n)] at a

end CodexBAvocetasUnaComparacionDePesosEnteros
#print axioms CodexBAvocetasUnaComparacionDePesosEnteros.umbral_suma
#print axioms CodexBAvocetasUnaComparacionDePesosEnteros.previo
