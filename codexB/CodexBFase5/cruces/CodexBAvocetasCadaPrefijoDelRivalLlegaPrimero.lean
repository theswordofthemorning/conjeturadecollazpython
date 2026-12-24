import CodexBAvocetasDecidirTodasLasEsquinasConLasListasCortas

/- Codex B · R1843 · Avocetas. Cada prefijo del primer rival también es primero. El peso de cada prefijo corto lo incluye entre las firmas difíciles. -/
namespace CodexBAvocetasCadaPrefijoDelRivalLlegaPrimero
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno (Primero minimo alta bajo tres)
open CodexBAvocetasUnSoloPesoParaElRivalMasRapido (cotas)
open CodexBAvocetasUnIndicePorCadaDocePasosDelPrimerSocio (techo candidato lista_corta obtiene localiza cuenta_candidatos)
open CodexBAvocetasElPesoDeUnaFirmaDificil (candidatos)
open CodexBAvocetasDiecinueveVeinteavos (sumaTotal raiz potencia)
open CodexBAvocetasElErrorDeLosPrimerosBits (iguales)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z B C D E G H K L M N P Q R : ℕ}

theorem prefijo (m : Primero n y k x) (l : i≤k) : Primero n (iterar i x) i x := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  refine ⟨m.1,rfl,fun j v a w e=>?_⟩
  exact m.2.2 (j+r) (by omega) a w (by rw [sumar,e,←sumar,m.2.1])

theorem proporcion (m : Primero n y k x) (a : 0< i) (t : i≤min n k) :
    3*2^i<4*3^peso i x := by
  have r := m.1
  have b := pocos i x
  obtain ⟨p,q⟩ := le_min_iff.mp t
  apply Nat.lt_of_mul_lt_mul_right (a:=n)
  calc
    _ ≤ 3*2^i*iterar i x := Nat.mul_le_mul_left _ (alta m a q)
    _ = 3*(2^i*iterar i x) := mul_assoc ..
    _ ≤ _ := (cotas (prefijo m q) a).2
    _ < 3^peso i x*(4*n) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = _ := by ac_rfl

theorem firma (m : Primero n y k x) (a : 0< i) (t : i≤min n k) :
    x%2^i∈candidatos i := by
  have u := Nat.mod_modEq x (2^i)
  have p : x%2^i%2=x%2 := u.of_dvd (dvd_pow_self _ a.ne')
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),?_,?_⟩
  · rw [p]; exact (bajo m (by omega)).1
  rw [(iguales u le_rfl).1]
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) (proporcion m a t)

def radio (n k : ℕ) := min n k/3

theorem intervalo (m : Primero n y k x) (a : 0<k) :
    x≤techo n y k ∧ techo n y k-x≤radio n k := by
  obtain ⟨p,q⟩ := obtiene m
  refine ⟨p,?_⟩
  unfold radio
  by_cases h : n<k
  · rw [techo,ite_eq_right a.ne',ite_eq_left h]
    have b := (bajo m a).2
    omega
  omega

end CodexBAvocetasCadaPrefijoDelRivalLlegaPrimero
#print axioms CodexBAvocetasCadaPrefijoDelRivalLlegaPrimero.prefijo
#print axioms CodexBAvocetasCadaPrefijoDelRivalLlegaPrimero.proporcion
#print axioms CodexBAvocetasCadaPrefijoDelRivalLlegaPrimero.firma
#print axioms CodexBAvocetasCadaPrefijoDelRivalLlegaPrimero.intervalo
