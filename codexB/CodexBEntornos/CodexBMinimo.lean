import Reinicios

/- Codex B. Evaluar la imagen justo cuando la pendiente es mínima.
   Los límites de convergencia entran sólo como hipótesis. -/
namespace CodexBPiso
open Salidas Reinicios

def minimo (x j : Nat) :=
  ∀ i≤j, 2^i * 3^peso j x ≤ 2^j * 3^peso i x

theorem quitar {x j : Nat} (h : minimo x (j+1)) : minimo (T x) j := by
  intro i hi
  have v:=h (i+1) (by omega)
  rw [peso,peso,Nat.pow_succ',Nat.pow_succ',Nat.pow_add,Nat.pow_add,
      Nat.mul_assoc 2,Nat.mul_assoc 2] at v
  have e:=Nat.le_of_mul_le_mul_left v (by decide)
  rw [Nat.mul_left_comm (2^i),Nat.mul_left_comm (2^j)] at e
  exact Nat.le_of_mul_le_mul_left e (Nat.pow_pos (by decide))

theorem noMayor {x j : Nat} (h : minimo x j) : 3^peso j x ≤ 2^j := by
  have v:=h 0 (Nat.zero_le _)
  simpa only [peso,Nat.pow_zero,Nat.one_mul,Nat.mul_one] using v

theorem altura {x j : Nat} (h : minimo x j) :
    2^j * iterar j x ≤ 3^peso j x * x + j*2^j := by
  induction j generalizing x with
  | zero => simp [iterar,peso]
  | succ j ih =>
    have b:=quitar h
    have k:=Nat.mul_le_mul_left 2 (ih b)
    have g : 2*T x ≤ 3^(x%2)*x+1 := by
      unfold T
      rcases Nat.mod_two_eq_zero_or_one x with u|u <;> rw [u] <;> simp <;> omega
    have r:=Nat.mul_le_mul_left (3^peso j (T x)) g
    rw [Nat.mul_left_comm,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc (3^peso j (T x)),
       Nat.mul_comm (3^peso j (T x)) (3^(x%2)),←Nat.pow_add] at r
    rw [iterar,peso,Nat.pow_succ',Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
    rw [Nat.mul_add,Nat.mul_left_comm 2 j] at k
    have l:=noMayor b
    omega

theorem piso {x j K B : Nat} (h : minimo x j) (t : j≤K)
    (v : B ≤ iterar j x) : 2^j*(B-K)≤3^peso j x*x := by
  have g:=Nat.mul_le_mul_left (2^j) v
  have r:=Nat.mul_le_mul_right (2^j) t
  have a:=altura h
  rw [Nat.mul_sub,Nat.mul_comm (2^j) K]
  omega

def llega (B D : Nat) := ∀ y, 0<y → y<B → ∀ i, D≤i → iterar i y ≤ 2

theorem positiva {x : Nat} (p : 0<x) (j : Nat) : 0<iterar j x := by
  induction j generalizing x with
  | zero => exact p
  | succ j ih => exact ih (by unfold T; split <;> omega)

theorem ventana {x d K B D : Nat} (p : 0<x)
    (h : llega B D) (t : K+D≤d) (z : 2<iterar d x) (i : Nat) (r : i≤K) :
    B ≤ iterar i x := by
  by_cases g : iterar i x < B
  · have b:=h _ (positiva p i) g (d-i) (by omega)
    rw [←sumar,Nat.add_sub_of_le (by omega)] at b
    omega
  omega

#print axioms altura
#print axioms piso
#print axioms ventana
end CodexBPiso
