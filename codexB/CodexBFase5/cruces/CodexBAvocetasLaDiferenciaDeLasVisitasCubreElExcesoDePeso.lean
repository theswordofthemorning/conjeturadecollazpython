import CodexBAvocetasElSaldoDelEncuentroBajaEnCadaDesvio

/- Codex B · R1912 · Avocetas. En todo prefijo que puede cerrar, el rival alcanza al menos la visita multiplicada por tres a la diferencia de pesos, más media unidad por cada unidad de exceso del factor. -/
namespace CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes impar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (exacto)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (mas_peso diferencia)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso Falla)
open CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto (Junta)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {α β γ θ ω : ℚ}
open CodexBAvocetasElSaldoDelEncuentroBajaEnCadaDesvio (saldo ordenadas cota sube gasta)

def potencia (i n x : ℕ) := 3^(peso i x-peso i n)

theorem factoriza (p : peso i n≤peso i x) :
    inversa i n=potencia i n x*inversa i x := by
  rw [inversa,inversa,potencia]
  push_cast
  have h : (3:ℚ)^(peso i x-peso i n)*3^peso i n=3^peso i x := by
    rw [←pow_add,Nat.sub_add_cancel p]
  field_simp
  linear_combination -h

theorem identidad (i n x : ℕ) :
    4*((iterar i x:ℚ)*inversa i x-iterar i n*inversa i n)=
    4*((x:ℚ)-n)-saldo i n x+(inversa i n-inversa i x) := by
  rw [exacto,exacto,saldo,sum_sub_distrib]
  linarith only [CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.suma i n,CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.suma i x]

theorem presupuesto (h : Paralela L n (n+j)) (l : i≤L) :
    saldo i n (n+j)+(inversa i n-inversa i (n+j))≤4*(j:ℚ) := by
  rcases l.eq_or_lt with rfl|b
  · rw [show inversa i n=inversa i (n+j) by rw [inversa,inversa,h.2.1],sub_self,add_zero]
    exact (cota h le_rfl).2
  rw [←sube]
  exact (cota h b).2

theorem cubierto (h : Paralela L n (n+j)) (l : i≤L) :
    potencia i n (n+j)*(2*iterar i n+1)≤2*iterar i (n+j)+1 := by
  have a := identidad i n (n+j)
  have z := presupuesto h l
  have e := factoriza (h.2.2 i l)
  push_cast at a
  rw [e] at a z
  have p : (potencia i n (n+j):ℚ)*(2*iterar i n+1)≤2*iterar i (n+j)+1 := by
    apply le_of_mul_le_mul_right _ (positiva i (n+j))
    linarith only [a,z]
  exact_mod_cast p

end CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso
#print axioms CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso.factoriza
#print axioms CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso.identidad
#print axioms CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso.presupuesto
#print axioms CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso.cubierto
