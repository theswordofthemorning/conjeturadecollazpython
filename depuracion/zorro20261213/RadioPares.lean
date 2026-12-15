/- Comprobaciones aritméticas de la ley de pares. La identificación de
   la distribución límite por sumas de Riemann queda en la ficha. -/
import TernasOrden
namespace Franjas.Orden
set_option maxHeartbeats 6000000

-- En un bloque de siete hay dos elegidas a,b y se guardan las alturas
-- a−1,b−2. Los niveles interiores son 1,2,3.
def nivel (x : Par) (i : Nat) := if x.1-1=i ∨ x.2-2=i then 1 else 0

theorem cuentaBloque : pares.all (fun x =>
    P x + nivel x 1 + nivel x 2 + nivel x 3 == 2) := by decide +kernel

theorem sumaBloques (l : List Par) (h : ∀ x ∈ l, x ∈ pares) :
    (l.map P).sum+(l.map (nivel · 1)).sum+
    (l.map (nivel · 2)).sum+(l.map (nivel · 3)).sum=2*l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have t := List.all_eq_true.mp cuentaBloque x (h x (by simp))
    simp only [beq_iff_eq] at t
    have v := ih (fun y k => h y (by simp [k]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

-- La probabilidad límite de quedar fuera del radio r/1000 es
-- x^6*(28−24*x+3*x^2)/7 con x=1−3*r/1000 y 0≤r≤333.
def cola (r : Nat) :=
  let x := 1000-3*r
  x^6*(28*1000^2-24*1000*x+3*x^2)

def borde (v r : Nat) :=
  100*cola r < (100-v)*7*1000^8 ∧ (100-v)*7*1000^8 < 100*cola (r-1)

theorem milesimas : borde 50 54 ∧ borde 90 133 ∧ borde 95 158 := by
  unfold borde cola
  decide +kernel

#print axioms cuentaBloque
#print axioms sumaBloques
#print axioms milesimas
end Franjas.Orden
