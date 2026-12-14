/- Familia infinita que toca la recta de Franjas.optimo. -/
import AlturaVecinas
namespace Franjas
open Salidas Reinicios AlturaVecinas
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def base : Nat := 70170707239390476756737019
def origen (t : Nat) := base + 2^88*t
def acota (x m : Nat) :=
  (531441*base+2748341 ≥ 65536*x) && (531441*2^88 ≥ 65536*m)

def tramo (k : Nat) (x y a b : Nat) : Bool :=
  (base ≤ x) && (2^88 ≤ 2^k*a) && acota x (2^k*a) && acota y (2^k*b)

def controla : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,x,y,a,b => tramo 0 x y a b && (x == y) && (a == b)
  | k+1,x,y,a,b => tramo (k+1) x y a b && (x != y) &&
      controla k (T x) (T y) (3^(x%2)*a) (3^(y%2)*b)

def BandaFisica (n x y : Nat) :=
  n ≤ x ∧ 65536 * max x y ≤ 531441*n+2748341

theorem fisica {x y a b k : Nat} (r : tramo k x y a b) (t : Nat) :
    BandaFisica (origen t) (x+2^k*(a*t)) (y+2^k*(b*t)) := by
  simp only [tramo,acota,Bool.and_eq_true,decide_eq_true_eq] at r
  obtain ⟨⟨⟨f,g⟩,⟨i,j⟩⟩,⟨l,m⟩⟩ := r
  have u := Nat.mul_le_mul_right t g
  have v := Nat.mul_le_mul_right t j
  have w := Nat.mul_le_mul_right t m
  simp only [Nat.mul_assoc] at u v w
  unfold BandaFisica origen
  rw [Nat.max_def]
  split <;> omega

theorem camino {x y a b k : Nat} (r : controla k x y a b) (t : Nat) :
    ∀ i ≤ k, BandaFisica (origen t)
      (iterar i (x+2^k*(a*t))) (iterar i (y+2^k*(b*t))) := by
  induction k generalizing x y a b with
  | zero =>
    simp only [controla,Bool.and_eq_true] at r
    intro i hi
    have : i=0 := by omega
    subst i
    exact fisica r.1.1 t
  | succ k ih =>
    simp only [controla,Bool.and_eq_true] at r
    intro i hi
    cases i with
    | zero => exact fisica r.1.1 t
    | succ i =>
      rw [iterar,iterar,(bit x k (a*t)).2,(bit y k (b*t)).2,
        ← Nat.mul_assoc (3^(x%2)),← Nat.mul_assoc (3^(y%2))]
      exact ih r.2 i (by omega)

theorem recta (t : Nat) : Fusion (origen t) 88 ∧
    (∀ i ≤ 88, BandaFisica (origen t) (iterar i (origen t)) (iterar i (origen t + 1))) ∧
    65536*iterar 16 (origen t+1) = 531441*origen t+2748341 := by
  have r : controla 88 base (base+1) 1 1 = true := by decide +kernel
  have w := camino r t
  have e : origen t+1=base+1+2^88*t := by unfold origen; omega
  have j : origen t+1=23548+2^16*(1070720020132300975902+2^72*t) := by unfold origen base; omega
  refine ⟨?_,?_,?_⟩
  · unfold Fusion
    rw [e]
    have a := alzar 88 base t
    have b := alzar 88 (base+1) t
    unfold origen
    rw [a.1,a.2,b.1,b.2,show peso 88 base = peso 88 (base+1) by decide +kernel,
      show iterar 88 base = iterar 88 (base+1) by decide +kernel]
    exact ⟨rfl,rfl⟩
  · rw [e]
    simp only [Nat.one_mul] at w
    exact w
  · rw [j,(alzar 16 23548 _).1,show peso 16 23548=12 by decide +kernel,
      show iterar 16 23548=190988 by decide +kernel]
    unfold origen base
    omega

#print axioms recta
end Franjas
