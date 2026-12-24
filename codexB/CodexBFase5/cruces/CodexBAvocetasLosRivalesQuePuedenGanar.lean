import CodexBAvocetasUnTercioPorCadaPasoImpar

/- Codex B · R1379 · Avocetas. Todo rival con multiplicador al menos igual parte como mucho un tercio del peso por encima del origen. -/
namespace CodexBAvocetasLosRivalesQuePuedenGanar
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

theorem comparar (e : iterar k x=iterar d n)
    (f : 2^k*3^peso d n≤2^d*3^peso k x) :
    3^peso d n*x≤2^d*iterar d n := by
  have a := Nat.mul_le_mul_right x f
  have b := Nat.mul_le_mul_left (2^d) ((Nat.le_add_right
    (3^peso k x*x) (extra k x)).trans_eq (identidad k x).symm)
  rw [e,mul_left_comm (2^d) (2^k)] at b
  rw [mul_assoc,mul_assoc] at a
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^k)
  exact a.trans b

theorem cerca (h : Previa d n) (e : iterar k x=iterar d n)
    (f : 2^k*3^peso d n≤2^d*3^peso k x) : x≤n+peso d n/3 := by
  have a := (Nat.mul_le_mul_left 3 (comparar e f)).trans (origen h)
  rw [mul_left_comm] at a
  have b := Nat.le_of_mul_le_mul_left a (by positivity)
  omega

theorem radio (h : Previa d n) (e : iterar k x=iterar d n)
    (f : 2^k*3^peso d n≤2^d*3^peso k x) : x≤n+d/3 :=
  (cerca h e f).trans (Nat.add_le_add_left (Nat.div_le_div_right (pocos d n)) _)

end CodexBAvocetasLosRivalesQuePuedenGanar
#print axioms CodexBAvocetasLosRivalesQuePuedenGanar.comparar
#print axioms CodexBAvocetasLosRivalesQuePuedenGanar.cerca
#print axioms CodexBAvocetasLosRivalesQuePuedenGanar.radio
