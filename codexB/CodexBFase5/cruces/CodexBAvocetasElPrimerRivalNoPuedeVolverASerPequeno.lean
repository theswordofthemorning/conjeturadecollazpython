import CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen

/- Codex B · R1837 · Avocetas. Antes de llegar por primera vez al destino, el rival no repite visitas y desde su primer paso queda por encima del umbral. -/
namespace CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno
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

def Primero (n y k x : ℕ) := x<n ∧ iterar k x=y ∧
  ∀j<k,∀a<n,iterar j a≠y

theorem minimo (h : ∃k≤K,∃x<n,iterar k x=y) : ∃k≤K,∃x,Primero n y k x := by
  classical
  obtain ⟨l,x,p,u⟩ := Nat.find_spec h
  refine ⟨_,l,x,p,u,fun j s a r t=>?_⟩
  exact (Nat.find_min h s) ⟨s.le.trans l,a,r,t⟩

theorem alta (m : Primero n y k x) (l : 0< i) (t : i≤k) : n≤ iterar i x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le t
  by_contra! z
  exact m.2.2 j (by omega) _ z (by rw [←sumar,m.2.1])

theorem sube (m : Primero n y k x) (t : i≤k) : x≤ iterar i x := by
  rcases Nat.eq_zero_or_pos i with rfl|p
  · rw [iterar]
  exact m.1.le.trans (alta m p t)

theorem distinto (m : Primero n y k x) (l : i<j) (t : j≤k) :
    iterar i x≠iterar j x := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le t
  intro e
  exact m.2.2 (i+a) (by omega) x m.1 (by rw [sumar,e,←sumar,m.2.1])

theorem no_repite (m : Primero n y k x) :
    Set.InjOn (fun i=>iterar i x) (↑(range (k+1)) : Set ℕ) := by
  intro i p j q t
  have a := mem_range.mp p
  have b := mem_range.mp q
  rcases lt_trichotomy i j with l|l|l
  · exact (distinto m l (by omega) t).elim
  · exact l
  exact (distinto m l (by omega) t.symm).elim

theorem bajo (m : Primero n y k x) (l : 0<k) : x%2=1 ∧ 2*n≤3*x+1 := by
  have t := alta m (by decide : 0<1) l
  have a := m.1
  simp only [iterar] at t
  rw [T] at t
  split at t <;> omega

theorem tres (m : Primero n y k x) (l : 2≤k) : x%4=3 := by
  have t := alta m (by decide : 0<2) l
  have a := m.1
  have b := (bajo m (by omega)).1
  simp only [iterar] at t
  have z : T x=(3*x+1)/2 := by rw [T,ite_eq_right (by omega)]
  rw [z,T] at t
  split at t <;> omega

end CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno
#print axioms CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno.minimo
#print axioms CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno.alta
#print axioms CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno.sube
#print axioms CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno.distinto
#print axioms CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno.no_repite
#print axioms CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno.bajo
#print axioms CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno.tres
