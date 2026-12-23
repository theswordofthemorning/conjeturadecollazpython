import CodexBDosRespuestasSiempre
import CodexBTablaDeUnaSalida
import CodexBGradoEnNueve

/- Codex B · Se fijan tantos pasos de la red funcional como se quiera,
   con sus cortes, citas, grados, pesos y residuos de todas las fechas
   entre cero y 45. Se conservan en progresiones completas. -/
namespace CodexBLecturaLocalDeRamas
open Salidas (iterar)
open Reinicios (alzar peso)
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue corte cita plazo)
open CodexBTablaDeUnaSalida (modulo tabla coef)
open CodexBGradoDeLaSalida (grado cuenta fechas)
open CodexBGradoEnNueve (criterio Admite)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {a b x y m j d n : ℕ}
set_option maxHeartbeats 1500000

def Traza (m x y : ℕ) := ∀ j≤45, peso j x=peso j y ∧
    iterar j x ≡ iterar j y [MOD m] ∧ iterar j x%9 = iterar j y%9
def Datos (m x y : ℕ) := corte x=corte y ∧ cita x=cita y ∧ grado x=grado y ∧ Traza m x y
def Lee (m d x y : ℕ) := ∀ i≤d, Datos m (sigue^[i] x) (sigue^[i] y)
def paso (m d : ℕ) := (modulo 45)^(d+1)*(9*m)

theorem alza (x m n : ℕ) : Traza m x (x+modulo 45*(9*m*n)) := by
  intro j h
  have b : 2^j∣modulo 45 :=
    dvd_trans (Nat.pow_dvd_pow 2 h) (by decide +kernel : 2^45∣modulo 45)
  obtain ⟨q,g⟩ := b
  rw [g,mul_assoc,(alzar _ _ _).2,(alzar _ _ _).1]
  rw [show 3^peso j x*(q*(9*m*n))=9*m*(3^peso j x*q*n) by ring]
  have u : iterar j x+9*m*(3^peso j x*q*n) ≡ iterar j x [MOD 9*m] :=
    Nat.add_mul_mod_self_left _ _ _
  exact ⟨rfl,u.symm.of_dvd (dvd_mul_left _ _),u.symm.of_dvd (dvd_mul_right _ _)⟩

theorem mismoGrado (p : viajero x) (q : viajero y) (e : corte x=corte y)
    (t : Traza m x y) : grado x=grado y := by
  have u : x%3=y%3 := by
    have v := (t 0 (by decide)).2.2
    rw [iterar,iterar] at v
    omega
  have f : fechas x=fechas y := by
    ext i
    rw [criterio p,criterio q,e]
    by_cases l : i<corte y
    · rw [Admite,Admite,u,(t i (by have := plazo y;omega)).2.2]
    simp [l]
  rw [cuenta,cuenta,f]

theorem tramo (p : viajero x) (m n : ℕ) : Datos m x (x+modulo 45*(9*m*n)) := by
  obtain ⟨q,e,f,_⟩ := tabla p (plazo x) (9*m*n)
  have t := alza x m n
  exact ⟨e.symm,f.symm,mismoGrado p q e.symm t,t⟩

theorem conserva (p : viajero x) (m d n : ℕ) : Lee m d x (x+paso m d*n) := by
  induction d generalizing x n with
  | zero =>
    intro i l
    rw [show i=0 by omega,Function.iterate_zero_apply,Function.iterate_zero_apply,
      paso,pow_one,mul_assoc]
    exact tramo p m n
  | succ d ih =>
    have g : paso m (d+1)*n=modulo 45*(9*m*((modulo 45)^(d+1)*n)) := by
      unfold paso;rw [pow_succ _ (d+1)];ring
    rw [g]
    intro i l
    cases i with
    | zero => exact tramo p m _
    | succ i =>
      have k := (tabla p (plazo x) (9*m*((modulo 45)^(d+1)*n))).2.2.2
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,k]
      have f : viajero (sigue x) := (CodexBRedFuncional.mantiene p 1).1
      rw [show coef 45 x*(589824*(9*m*((modulo 45)^(d+1)*n)))=
        paso m d*(coef 45 x*589824*n) by unfold paso;ring]
      exact ih f _ i (by omega)

end CodexBLecturaLocalDeRamas
#print axioms CodexBLecturaLocalDeRamas.alza
#print axioms CodexBLecturaLocalDeRamas.mismoGrado
#print axioms CodexBLecturaLocalDeRamas.tramo
#print axioms CodexBLecturaLocalDeRamas.conserva
