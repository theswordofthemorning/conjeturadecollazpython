/- Desde un valor menor que 2^14 no se alcanza un inicio x de índice
   al menos 2^20. Sólo se verifica hasta el primer descenso en cada fila. -/
import PuertosHuella
namespace PisoEnlace
open Salidas

def Evita (z : Nat) := z%9≠2 ∨ z<9437186
def Seguro (a : Nat) := ∀ j, Evita (iterar j a)

def bajar (a : Nat) : Nat → Nat → Bool
  | 0, z => z<a
  | r+1, z => if z<a then true else
      (z%9 != 2 || z < 9437186) && bajar a r (T z)

theorem paso {a r z : Nat} (h : ∀ m, m<a → Seguro m)
    (p : bajar a r z=true) : Seguro z := by
  induction r generalizing z with
  | zero => exact h z (by simpa [bajar] using p)
  | succ r ih =>
    by_cases u : z<a
    · exact h z u
    simp [bajar,u] at p
    intro j
    cases j with
    | zero => exact p.1
    | succ j => rw [abrir]; exact ih p.2 j

def tabla : Nat → Nat → Bool
  | 0, z => z ≤ 2 || bajar z 105 z
  | n+1, z => tabla n (2*z) && tabla n (2*z+1)
set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

theorem tramos : tabla 14 0=true := by decide +kernel

theorem leer {n a z : Nat} (p : tabla n z=true) (l : 2^n*z≤a) (u : a<2^n*(z+1)) :
    a≤2 ∨ bajar a 105 a=true := by
  induction n generalizing z with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at l u
    rw [show a=z by omega]
    simpa [tabla] using p
  | succ n ih =>
    rw [tabla,Bool.and_eq_true] at p
    rw [Nat.pow_succ,Nat.mul_assoc] at l u
    by_cases b : a<2^n*(2*z+1)
    · exact ih p.1 l b
    exact ih p.2 (by omega) (by rw [show 2*z+1+1=2*(z+1) by omega]; exact u)

theorem evitar {a : Nat} (l : a<16384) : Seguro a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases b : a≤2
    · intro j
      have z : iterar j a≤2 := by
        induction j with
        | zero => exact b
        | succ j u =>
          rw [sumar j 1]
          change T (iterar j a)≤2
          unfold T; split <;> omega
      exact Or.inr (by omega)
    have q := (leer (a:=a) tramos (by omega) (by omega)).resolve_left b
    exact paso (fun m h => ih m h (by omega)) q

theorem piso {a j : Nat} (p : iterar j a%9=2) (h : 9437186≤iterar j a)
    (i : Nat) (l : i≤j) : 16384≤iterar i a := by
  apply Nat.le_of_not_lt
  intro v
  have e := evitar v (j-i)
  rw [← sumar,Nat.add_sub_of_le l] at e
  unfold Evita at e
  omega

#print axioms paso
#print axioms tramos
#print axioms evitar
#print axioms piso
end PisoEnlace
