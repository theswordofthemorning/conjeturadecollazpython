import Rastros

/- Encuentros a fecha y peso iguales en dos progresiones binarias.
   El patrón 100 se traduce a diferencias de los pesos en cuatro cortes. -/
namespace SinCien
open Salidas Reinicios Cota

def comprueba (x d : ℕ) (alta : Bool) :=
  (List.range (d+1)).all fun j =>
    (!(decide (j+3 ≤ d) &&
     decide (peso (j+1) x = peso j x + 1) &&
     decide (peso (j+3) x = peso (j+1) x))) &&
    (!alta || decide (j = 0) || decide (2^j < 3^peso j x))

def Condicion (x d : ℕ) (alta : Bool) : Prop :=
  (∀ j, j+3 ≤ d → peso (j+1) x = peso j x + 1 → peso (j+3) x ≠ peso (j+1) x) ∧
  (alta = true → ∀ j, 0<j → j≤d → 2^j < 3^peso j x)

theorem conserva (x d t j : ℕ) (e : j≤d) :
    peso j (x+2^d*t) = peso j x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [pow_add,mul_assoc]
  exact (alzar j x _).2

theorem refleja {x d : ℕ} {b : Bool} (t : ℕ)
    (e : comprueba x d b = true) : Condicion (x+2^d*t) d b := by
  rw [comprueba,List.all_eq_true] at e
  constructor
  · intro j l p q
    rw [conserva x d t _ (by omega),conserva x d t _ (by omega)] at p
    rw [conserva x d t _ (by omega),conserva x d t _ (by omega)] at q
    have a := e j (List.mem_range.mpr (by omega))
    simp [p,q,l] at a
  · intro g j hj jd
    rw [conserva _ _ _ _ jd]
    have a := (Bool.and_eq_true _ _).mp (e j (List.mem_range.mpr (by omega)))
    simpa [g,Nat.ne_of_gt hj] using a.2

abbrev Llega (d w x y : ℕ) : Prop := peso d x=w ∧ iterar d x=y

theorem familia {x d w y : ℕ} (t : ℕ) (e : Llega d w x y) :
    Llega d w (x+2^d*t) (y+3^w*t) := by
  obtain ⟨rfl,rfl⟩ := e
  exact ⟨(alzar _ _ _).2,(alzar _ _ _).1⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem treinta_dos (t : ℕ) :
    Condicion (3680763897+2^32*t) 32 false ∧
    Llega 32 20 (3680763897+2^32*t) (2988155504+3^20*t) ∧
    Llega 32 20 (3680763896+2^32*t) (2988155504+3^20*t) := by
  refine ⟨refleja t ?_, familia t ?_, familia t ?_⟩ <;> decide +kernel

theorem treinta_cuatro (t : ℕ) :
    Condicion (16906889895+2^34*t) 34 true ∧
    Llega 34 22 (16906889895+2^34*t) (30882430712+3^22*t) ∧
    Llega 34 22 (16906889894+2^34*t) (30882430712+3^22*t) ∧
    Llega 34 22 (16906889893+2^34*t) (30882430712+3^22*t) ∧
    Llega 34 22 (16906889892+2^34*t) (30882430712+3^22*t) := by
  refine ⟨refleja t ?_, familia t ?_, familia t ?_, familia t ?_, familia t ?_⟩ <;>
    decide +kernel

#print axioms treinta_dos
#print axioms treinta_cuatro
end SinCien
