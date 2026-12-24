import CodexBAvocetasUnTercioPorCadaVisitaImparDelPrimerRival

/- Codex B · R1840 · Avocetas. Con un reloj que no supera el origen, el peso del primer rival se lee con un logaritmo entero del destino. -/
namespace CodexBAvocetasUnSoloPesoParaElRivalMasRapido
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (coste inversa)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (exacto)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z B C D E G H K L M N P Q R : ℕ}
variable {F : Finset ℕ}
open CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno (Primero minimo alta sube distinto no_repite bajo tres)
open CodexBAvocetasOrdenarLasVisitasParaAcotarElCoste (factor borra maxima producto)
open CodexBAvocetasUnTercioPorCadaVisitaImparDelPrimerRival (impares cuenta aumenta escala suma)

def normal (y k b : ℕ) := 2^k*y/3^b
def numero (n y k : ℕ) := Nat.log 3 (3*(2^k*y)/(2*n-1))

theorem cotas (m : Primero n y k x) (p : 0<k) :
    3^peso k x*x≤2^k*y ∧ 3*(2^k*y)≤3^peso k x*(3*x+peso k x) := by
  have a := (bajo m p).1
  have b := suma m (by omega)
  rw [coste,div_le_div_iff₀ (by positivity) (by norm_num)] at b
  have t : extra k x*3≤peso k x*3^peso k x := by exact_mod_cast b
  rw [←m.2.1,identidad]
  exact ⟨Nat.le_add_right ..,by nlinarith only [t]⟩

theorem entero (m : Primero n y k x) (p : 0<k) :
    x≤normal y k (peso k x) ∧ 3*(normal y k (peso k x)-x)≤peso k x := by
  obtain ⟨a,b⟩ := cotas m p
  have u : 0<3^peso k x := by positivity
  have l : x≤normal y k (peso k x) := (Nat.le_div_iff_mul_le u).mpr (by rwa [mul_comm])
  have w : 3*normal y k (peso k x)≤3*x+peso k x := by
    apply Nat.le_of_mul_le_mul_left _ u
    apply le_trans _ b
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left 3 (Nat.mul_div_le _ _)
  exact ⟨l,by omega⟩

theorem logaritmo (m : Primero n y k x) (p : 0<k) (s : k≤n) :
    numero n y k=peso k x := by
  have t : 0<2*n-1 := by omega
  have l := (bajo m p).2
  have a := m.1
  have u := pocos k x
  obtain ⟨v,w⟩ := cotas m p
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · apply (Nat.le_div_iff_mul_le t).mpr
    calc
      _ ≤ 3^peso k x*(3*x) := Nat.mul_le_mul_left _ (by omega)
      _ = 3*(3^peso k x*x) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ v
  apply (Nat.div_lt_iff_lt_mul t).mpr
  apply lt_of_le_of_lt w
  rw [pow_succ,mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)

end CodexBAvocetasUnSoloPesoParaElRivalMasRapido
#print axioms CodexBAvocetasUnSoloPesoParaElRivalMasRapido.cotas
#print axioms CodexBAvocetasUnSoloPesoParaElRivalMasRapido.entero
#print axioms CodexBAvocetasUnSoloPesoParaElRivalMasRapido.logaritmo
