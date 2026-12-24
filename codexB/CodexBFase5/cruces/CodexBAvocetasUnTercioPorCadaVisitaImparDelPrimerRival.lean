import CodexBAvocetasOrdenarLasVisitasParaAcotarElCoste

/- Codex B · R1839 · Avocetas. El coste del primer rival está acotado por un tercio de su peso sin suponer firmeza de sus prefijos. -/
namespace CodexBAvocetasUnTercioPorCadaVisitaImparDelPrimerRival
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

def impares (k x : ℕ) := (range k).filter fun j=>iterar j x%2=1

theorem cuenta (k x : ℕ) : (impares k x).card=peso k x := by
  induction k with
  | zero => simp [impares,peso]
  | succ k ih =>
    rw [partes,impares,range_add_one,filter_insert,←impares]
    have t : k∉impares k x := by simp [impares]
    rcases Nat.mod_two_eq_zero_or_one (iterar k x) with s|s
    · rw [s,ite_eq_right (by decide : (0:ℕ)≠1),add_zero]
      exact ih
    rw [s,ite_eq_left rfl,card_insert_of_notMem t,ih]

theorem aumenta (q : 0< iterar j x) (u : iterar j x%2=1) :
    x+coste (j+1) x=(x+coste j x)*factor (iterar j x) := by
  have b : (0:ℚ)< iterar j x := by exact_mod_cast q
  have p : coste (j+1) x=coste j x+inversa j x/3 := by
    rw [coste,coste,inversa,extra,partes,u,ite_eq_right (by decide : (1:ℕ)≠0),pow_succ]
    push_cast
    ring
  rw [p,←add_assoc,←exacto,factor]
  field_simp

theorem escala (p : 0<x) (u : ∀j<k,x≤ iterar j x) :
    (x:ℚ)+coste k x=x*∏i∈impares k x,factor (iterar i x) := by
  induction k with
  | zero => simp [coste,extra,impares]
  | succ k ih =>
    have z := ih (fun j s=>u j (by omega))
    rw [impares,range_add_one,filter_insert,←impares]
    have t : k∉impares k x := by simp [impares]
    rcases Nat.mod_two_eq_zero_or_one (iterar k x) with h|h
    · have e : coste (k+1) x=coste k x := by
        rw [coste,extra,partes,h,ite_eq_left rfl,add_zero]
        rfl
      rw [h,ite_eq_right (by decide : (0:ℕ)≠1),e]
      exact z
    rw [aumenta (p.trans_le (u k (by omega))) h,z,h,ite_eq_left rfl,prod_insert t]
    rw [mul_assoc,mul_comm (∏i∈impares k x,factor (iterar i x))]

theorem suma (m : Primero n y k x) (p : 0<x) : coste k x≤(peso k x:ℚ)/3 := by
  let R := (impares k x).image fun j=>iterar j x
  have a : Set.InjOn (fun j=>iterar j x) (↑(impares k x) : Set ℕ) := by
    apply (no_repite m).mono
    intro j t
    exact mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp (mem_filter.mp t).1))
  have t : ∀z∈R,x≤z := by
    intro z v
    obtain ⟨j,r,rfl⟩ := mem_image.mp v
    exact sube m (mem_range.mp (mem_filter.mp r).1).le
  have v := producto p t
  unfold R at v
  rw [card_image_of_injOn a,cuenta,prod_image a,←escala p (fun j l=>sube m l.le)] at v
  exact (add_le_add_iff_left _).mp v

end CodexBAvocetasUnTercioPorCadaVisitaImparDelPrimerRival
#print axioms CodexBAvocetasUnTercioPorCadaVisitaImparDelPrimerRival.cuenta
#print axioms CodexBAvocetasUnTercioPorCadaVisitaImparDelPrimerRival.aumenta
#print axioms CodexBAvocetasUnTercioPorCadaVisitaImparDelPrimerRival.escala
#print axioms CodexBAvocetasUnTercioPorCadaVisitaImparDelPrimerRival.suma
