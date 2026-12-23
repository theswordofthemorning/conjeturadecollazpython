import CodexBDosUmbrales

/- Codex B · El suelo de una clase impide inversiones de los
   desplazamientos de toda la carta a la vez. -/
namespace CodexBOrdenPorSuelo
open Real
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBTrasladaCita (factor mueve)
open CodexBOrdenDelMapa (paso)
open CodexBCosteDelUno (angulo altura Suelo baja cobra)
open CodexBBrechaDelMapa (Brecha)
attribute [local irreducible] Salidas.T iterar peso
variable {x y z s t m D i j k l : ℕ}
set_option maxHeartbeats 2100000

def Respeta (D x : ℕ) :=
  ∀ i j y k l z, i≤D → j≤D → iterar j y = iterar i x →
    k≤D → l≤D → iterar l z = iterar k x → y≤z → paso D x i j y≤paso D x k l z

theorem orden (p : 0<m) (f : Brecha m D) (h : Suelo m y) (g : Suelo m z)
    (a : s≤2*D) (b : t≤2*D) (w : s≤D ∨ t≤D)
    (l : y≤z) (v : iterar s y = iterar t z) : altura s y≤altura t z := by
  by_contra! u
  exact (f _ _ _ _ a b w (Cota.tope _ _) (Cota.tope _ _) u).not_ge (cobra p h g l v)

theorem suma (i j x : ℕ) : altura (i+j) x=altura i x+altura j (iterar i x) := by
  unfold altura angulo
  rw [Cota.sumaPeso]
  push_cast
  ring

theorem formula (h : i≤D) (u : j≤D) (x y : ℕ) :
    log (paso D x i j y)=log ((6:ℝ)^D)+altura j y-altura i x := by
  have t : peso j y≤D := (Cota.tope j y).trans u
  unfold paso factor altura angulo
  push_cast
  rw [log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow,Nat.cast_add,Nat.cast_sub t,Nat.cast_sub h,
    show (6:ℝ)=2*3 by norm_num,log_mul (by norm_num) (by norm_num)]
  ring

theorem impide (h : Suelo m x) (p : 0<m) (f : Brecha m D) : Respeta D x := by
  intro i j y k l z u v e a b g w
  have t : iterar (j+(k-i)) y = iterar (l+(i-k)) z := by
    rw [sumar,sumar,e,g,←sumar,←sumar,show i+(k-i)=k+(i-k) by omega]
  have r := orden p f (baja h e) (baja h g) (by omega) (by omega) (by omega) w t
  have q := suma i (k-i) x
  rw [show i+(k-i)=k+(i-k) by omega,suma k] at q
  rw [suma,suma,e,g] at r
  have y₀ : (0:ℝ)<paso D x i j y := by unfold paso factor;positivity
  have z₀ : (0:ℝ)<paso D x k l z := by unfold paso factor;positivity
  have s : (paso D x i j y:ℝ)≤paso D x k l z := by
    rw [←log_le_log_iff y₀ z₀,formula u v,formula a b]
    linarith only [r,q]
  exact_mod_cast s

theorem conserva (f : Respeta D x)
    (u : i≤D) (v : j≤D) (e : iterar j y = iterar i x)
    (a : k≤D) (b : l≤D) (g : iterar l z = iterar k x) (n : ℕ) :
    mueve x i D j y n ≤ mueve x k D l z n ↔ y≤z := by
  change y+paso D x i j y*n ≤ z+paso D x k l z*n ↔ _
  constructor
  · intro c
    by_contra! q
    have := Nat.mul_le_mul_right n (f _ _ _ _ _ _ a b g u v e q.le)
    omega
  intro c
  exact Nat.add_le_add c (Nat.mul_le_mul_right n (f _ _ _ _ _ _ u v e a b g c))

end CodexBOrdenPorSuelo
#print axioms CodexBOrdenPorSuelo.orden
#print axioms CodexBOrdenPorSuelo.suma
#print axioms CodexBOrdenPorSuelo.formula
#print axioms CodexBOrdenPorSuelo.impide
#print axioms CodexBOrdenPorSuelo.conserva
