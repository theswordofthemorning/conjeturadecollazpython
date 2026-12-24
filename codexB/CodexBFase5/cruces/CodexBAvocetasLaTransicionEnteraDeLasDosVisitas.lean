import CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas

/- Codex B · R1946 · Avocetas. Se actualizan la potencia y la diferencia con sólo el bit de la guía. Las dos divisiones son exactas a lo largo de todo caso admisible. -/
namespace CodexBAvocetasLaTransicionEnteraDeLasDosVisitas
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
open CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas (distancia grande descompone escala pesos bit)

def paso (a q d : ℕ) : ℕ × ℕ :=
  let t := (d+a)%2
  let r := q*3^t/3^a
  (r,(3^t*d+t-r*a)/2)

theorem doble (x : ℕ) : 2*T x=3^(x%2)*x+x%2 := by
  rcases Nat.mod_two_eq_zero_or_one x with p|p
  · rw [p,pow_zero,T,ite_eq_left p]
    omega
  rw [p,pow_one,T,ite_eq_right (by omega)]
  omega

theorem siguiente (h : Paralela L n (n+j)) (v : i<L) :
    2*distancia (i+1) n (n+j)+potencia (i+1) n (n+j)*(iterar i n%2)=
    3^(iterar i (n+j)%2)*distancia i n (n+j)+iterar i (n+j)%2 := by
  let q := potencia i n (n+j)
  let r := potencia (i+1) n (n+j)
  let a := iterar i n%2
  let t := iterar i (n+j)%2
  have b : r*3^a=q*3^t := pesos h v
  apply Nat.add_left_cancel (n:=q*3^t*iterar i n)
  calc
    _ = r*(3^a*iterar i n+a)+2*distancia (i+1) n (n+j) := by rw [←b];unfold r a;ring
    _ = r*(2*T (iterar i n))+2*distancia (i+1) n (n+j) := by rw [doble]
    _ = 2*(r*iterar (i+1) n+distancia (i+1) n (n+j)) := by rw [visita];ring
    _ = 2*iterar (i+1) (n+j) := by rw [descompone h v]
    _ = 3^t*iterar i (n+j)+t := by rw [visita,doble]
    _ = 3^t*(q*iterar i n+distancia i n (n+j))+t := by unfold q;rw [←descompone h v.le]
    _ = _ := by unfold t;ring

theorem cuenta (h : Paralela L n (n+j)) (v : i<L) :
    paso (iterar i n%2) (potencia i n (n+j)) (distancia i n (n+j))=
    (potencia (i+1) n (n+j),distancia (i+1) n (n+j)) := by
  unfold paso
  dsimp only
  rw [←bit h v.le,←pesos h v,Nat.mul_div_cancel _ (by positivity),←siguiente h v,
    Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

end CodexBAvocetasLaTransicionEnteraDeLasDosVisitas
#print axioms CodexBAvocetasLaTransicionEnteraDeLasDosVisitas.doble
#print axioms CodexBAvocetasLaTransicionEnteraDeLasDosVisitas.siguiente
#print axioms CodexBAvocetasLaTransicionEnteraDeLasDosVisitas.cuenta
