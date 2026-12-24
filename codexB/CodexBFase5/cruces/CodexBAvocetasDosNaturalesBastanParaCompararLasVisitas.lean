import CodexBAvocetasLaFaseNormalizadaSeParteEnDos

/- Codex B · R1945 · Avocetas. La potencia que recoge el exceso de peso y la diferencia después de descontarla son naturales durante toda reunión admisible. Basta su paridad para identificar el siguiente bit rival. -/
namespace CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasLaFirmaDelSufijo (partes impar)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa positiva)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso Falla)
open CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso (potencia cubierto)
open CodexBAvocetasUnaSolaUnidadEnLasDosParidades (dobla)
open CodexBAvocetasSinAcotarElLargoDeLaGuia (Descartadas)
open CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado (Escapa)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (relativa visita avanza rango lee)

def distancia (i n x : ℕ) := iterar i x-potencia i n x*iterar i n

theorem grande (h : Paralela L n (n+j)) (t : i≤L) :
    potencia i n (n+j)*iterar i n≤ iterar i (n+j) := by
  have a := cubierto h t
  rw [mul_add,mul_one,←mul_assoc,mul_comm _ 2,mul_assoc] at a
  have : 0<potencia i n (n+j) := by unfold potencia;positivity
  omega

theorem descompone (h : Paralela L n (n+j)) (t : i≤L) :
    iterar i (n+j)=potencia i n (n+j)*iterar i n+distancia i n (n+j) :=
  (Nat.add_sub_of_le (grande h t)).symm

theorem escala (h : Paralela L n x) (t : i≤L) :
    potencia i n x*3^peso i n=3^peso i x := by
  rw [potencia,←pow_add,Nat.sub_add_cancel (h.2.2 i t)]

theorem pesos (h : Paralela L n x) (t : i<L) :
    potencia (i+1) n x*3^(iterar i n%2)=potencia i n x*3^(iterar i x%2) := by
  have u := escala h (show i+1≤L from t)
  rw [partes,partes,pow_add,pow_add,←escala h t.le] at u
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0<3^peso i n)
  calc
    _ = potencia (i+1) n x*(3^peso i n*3^(iterar i n%2)) := by ring
    _ = _ := by rw [u];ring

theorem bit (h : Paralela L n (n+j)) (t : i≤L) :
    iterar i (n+j)%2=(distancia i n (n+j)+iterar i n%2)%2 := by
  have e : potencia i n (n+j)%2=1 := impar _
  conv => lhs;rw [descompone h t,Nat.add_mod,Nat.mul_mod,e,one_mul]
  omega

end CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas
#print axioms CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas.grande
#print axioms CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas.descompone
#print axioms CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas.escala
#print axioms CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas.pesos
#print axioms CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas.bit
