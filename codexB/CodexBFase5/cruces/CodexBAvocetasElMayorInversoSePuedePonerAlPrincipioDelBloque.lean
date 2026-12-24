import CodexBAvocetasLaAlturaYLaDuracionDeLaExcursionQueHariaFalta

/- Codex B · R2001 · Avocetas. Si se rota un bloque para poner al principio su mayor inverso, el cociente respecto al máximo queda acotado posición por posición por la guía de peso mínimo para ciertos largos. -/
namespace CodexBAvocetasElMayorInversoSePuedePonerAlPrincipioDelBloque
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja escala limites)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (diferencia)
open CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil (encadena)
open CodexBAvocetasSinAcotarElLargoDeLaGuia (Descartadas)
open CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado (Escapa)
open CodexBAvocetasTreintaYDosMillonesDePasosDelRival (conjunto)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa positiva)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor rango)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior bajo resta)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (monotono)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R S : ℕ}
variable {α β γ : ℚ}

def Malla (B : ℕ) := ∀r,0<r → r<B → 3^(inferior r+minimo (B-r))≤2^B

theorem despues (t : inversa (k+i) n≤ inversa k n) :
    inversa (k+i) n≤ inversa k n*fase i := by
  rw [encadena] at t ⊢
  have q : inversa i (iterar k n)≤1 := le_of_mul_le_mul_left
    (by rw [mul_one];exact t) (positiva ..)
  rw [inversa,div_le_one (by positivity)] at q
  have b : minimo i≤peso i (iterar k n) :=
    Nat.clog_le_of_le_pow (show 2^i≤3^peso i (iterar k n) by exact_mod_cast q)
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤3) b)) (positiva ..).le

theorem antes (t : inversa k n≤ inversa (k+r) n) :
    inversa k n*escala r≤ inversa (k+r) n := by
  rw [encadena] at t ⊢
  have q : 1≤ inversa r (iterar k n) := le_of_mul_le_mul_left
    (by rw [mul_one];exact t) (positiva ..)
  rw [inversa,one_le_div (by positivity)] at q
  have b : peso r (iterar k n)≤ inferior r := by
    have v : 3^peso r (iterar k n)≤2^r := by exact_mod_cast q
    have z := (Nat.pow_lt_pow_iff_right (by decide : 1<3)).mp (v.trans_lt (bajo r).2)
    omega
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤3) b)) (positiva ..).le

theorem enlaza (a : Malla B) (p : 0<r) (l : r<B)
    (t : inversa k n≤ inversa (k+r) n) :
    inversa k n≤ inversa (k+r) n*fase (B-r) := by
  have u : 1≤escala r*fase (B-r) := by
    rw [escala,fase,factor,factor,div_mul_div_comm,←pow_add,←pow_add,
      Nat.add_sub_of_le l.le,one_le_div (by positivity)]
    exact_mod_cast a r p l
  calc
    _ ≤ inversa k n*(escala r*fase (B-r)) := le_mul_of_one_le_right (positiva ..).le u
    _ ≤ _ := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (antes t) (le_trans (by norm_num : (0:ℚ)≤1/3) (rango _).1.le)

end CodexBAvocetasElMayorInversoSePuedePonerAlPrincipioDelBloque
#print axioms CodexBAvocetasElMayorInversoSePuedePonerAlPrincipioDelBloque.despues
#print axioms CodexBAvocetasElMayorInversoSePuedePonerAlPrincipioDelBloque.antes
#print axioms CodexBAvocetasElMayorInversoSePuedePonerAlPrincipioDelBloque.enlaza
