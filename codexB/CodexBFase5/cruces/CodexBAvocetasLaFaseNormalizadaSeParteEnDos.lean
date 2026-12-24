import CodexBAvocetasLaPreguntaDePlazoFijoEsUnaListaFinita

/- Codex B · R1944 · Avocetas. Al normalizar la fase por la inversa corriente, la lectura de un bit sólo compara con dos. La actualización es una multiplicación por tres o por uno y una división por dos. -/
namespace CodexBAvocetasLaFaseNormalizadaSeParteEnDos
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

def relativa (α : ℚ) (i n : ℕ) := α/inversa i n

theorem visita (i n : ℕ) : iterar (i+1) n=T (iterar i n) := by
  rw [sumar,iterar,iterar]

theorem avanza (α : ℚ) (i n : ℕ) :
    2*relativa α (i+1) n=3^(iterar i n%2)*relativa α i n := by
  rw [relativa,relativa,inversa,inversa,partes,pow_add,pow_succ]
  field_simp
  rw [pow_add];ring

theorem rango (h : Franja α L n) (t : i≤L) :
    1≤relativa α i n ∧ relativa α i n<3 := by
  rw [relativa,one_le_div (positiva ..),div_lt_iff₀ (positiva ..)]
  exact h.2.2 i t

theorem lee (h : Franja α L n) (t : i<L) :
    iterar i n%2=1 ↔ relativa α i n<2 := by
  have e := avanza α i n
  have u := rango h (show i+1≤L from t)
  rcases Nat.mod_two_eq_zero_or_one (iterar i n) with p|p
  · rw [p,pow_zero] at e
    exact iff_of_false (by omega) (by linarith only [e,u.1])
  rw [p,pow_one] at e
  exact iff_of_true p (by linarith only [e,u.2])

end CodexBAvocetasLaFaseNormalizadaSeParteEnDos
#print axioms CodexBAvocetasLaFaseNormalizadaSeParteEnDos.visita
#print axioms CodexBAvocetasLaFaseNormalizadaSeParteEnDos.avanza
#print axioms CodexBAvocetasLaFaseNormalizadaSeParteEnDos.rango
#print axioms CodexBAvocetasLaFaseNormalizadaSeParteEnDos.lee
