/- Comparación de productos mediante una inyección de posiciones. -/
import LongitudPrefijos
namespace ProductoInyectivo
open ProductoOrbita
variable {a n l : Nat} {f g : Nat → Nat}

theorem omitir (f : Nat → Nat) (b : a<n) :
    prod (fun i => if i=a then 1 else f i) n * f a = prod f n := by
  let u (i : Nat) := if i=a then 1 else f i
  let v (i : Nat) := if i=a then f a else 1
  have t : prod v n=f a := unico (f:=id) (N:=a) (f a) (fun i j t _ => by
    change i≠j; omega) ⟨a,b,rfl⟩
  have h : prod (fun i => u i*v i) n=prod f n := by
    apply iguales
    intro i _
    by_cases e : i=a
    · simp [u,v,e]
    simp [u,v,e]
  rw [multiplicar,t] at h
  exact h

theorem positivo (a : ∀ i, i<n → 0<f i) : 0<prod f n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [prod]
    exact Nat.mul_pos (ih (fun i t => a i (by omega))) (a n (by omega))

theorem comparar (p : ∀ i, i<n → 0<f i) (a : ∀ i, i<l → g i<n)
    (b : ∀ i j, i<j → j<l → g i≠g j) :
    prod (fun i => f (g i)) l≤prod f n := by
  induction l generalizing f with
  | zero => exact positivo p
  | succ l ih =>
    let u (j : Nat) := if j=g l then 1 else f j
    have v (i : Nat) (t : i<n) : 0<u i := by
      unfold u; split
      · decide
      exact p i t
    have h := ih v (fun i t => a i (by omega)) (fun i j d e => b i j d (by omega))
    have w : prod (fun i => f (g i)) l=prod (fun i => u (g i)) l :=
      iguales fun i t => (if_neg (b i l t (by omega))).symm
    have e : prod u n*f (g l)=prod f n := omitir f (a l (by omega))
    rw [prod,w,← e]
    exact Nat.mul_le_mul_right _ h

end ProductoInyectivo
#print axioms ProductoInyectivo.comparar
