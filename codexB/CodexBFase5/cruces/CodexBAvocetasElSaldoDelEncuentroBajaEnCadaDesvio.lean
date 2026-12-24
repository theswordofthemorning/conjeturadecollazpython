import CodexBAvocetasUnaSolaDistanciaAdmisibleDecideTodosLosHorizontesGrandes

/- Codex B · R1911 · Avocetas. La suma acumulada de diferencias es creciente en sentido débil hasta el encuentro. Cada posición con pesos distintos gasta más de dos novenos. -/
namespace CodexBAvocetasElSaldoDelEncuentroBajaEnCadaDesvio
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

def saldo (i n x : ℕ) := ∑k ∈ range i,(inversa k n-inversa k x)

theorem ordenadas (h : Paralela L n x) (v : i≤k) (z : k≤L) :
    saldo i n x≤saldo k n x := by
  unfold saldo
  exact sum_le_sum_of_subset_of_nonneg (range_mono v) fun j t _=>
    sub_nonneg.mpr (mas_peso (h.2.2 j ((mem_range.mp t).le.trans z)))

theorem cota (h : Paralela L n (n+j)) (v : i≤L) :
    0≤saldo i n (n+j) ∧ saldo i n (n+j)≤4*(j:ℚ) := by
  have a := ordenadas h (Nat.zero_le i) v
  have b := ordenadas h v le_rfl
  have c : saldo L n (n+j)=4*(j:ℚ) := by
    rw [saldo,←diferencia h]
    push_cast
    ring
  exact ⟨by simpa [saldo] using a,b.trans_eq c⟩

theorem sube (i n x : ℕ) : saldo (i+1) n x=saldo i n x+(inversa i n-inversa i x) :=
  sum_range_succ ..

theorem gasta (w : Franja α L n) (h : Paralela L n x)
    (l : i<L) (v : peso i n≠peso i x) : saldo i n x+2/9<saldo (i+1) n x := by
  have a := CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio.separacion ((h.2.2 _ l.le).lt_of_ne v)
  rw [sube]
  linarith only [a,(w.2.2 _ l.le).2,w.1]

end CodexBAvocetasElSaldoDelEncuentroBajaEnCadaDesvio
#print axioms CodexBAvocetasElSaldoDelEncuentroBajaEnCadaDesvio.ordenadas
#print axioms CodexBAvocetasElSaldoDelEncuentroBajaEnCadaDesvio.cota
#print axioms CodexBAvocetasElSaldoDelEncuentroBajaEnCadaDesvio.sube
#print axioms CodexBAvocetasElSaldoDelEncuentroBajaEnCadaDesvio.gasta
