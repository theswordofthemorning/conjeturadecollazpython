/- Inversión finita alternada tras quitar denominadores.
   Los pares y los pares desplazados cancelan los términos internos. -/
import MomentoTernario
namespace ContinuacionTernaria

def pares (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => pares f k + (f (2*k) - f (2*k+1))

theorem telescopio (f : Nat → Nat) (p : ∀ i, f (i+1)≤f i) (k : Nat) :
    pares f k + pares (fun i => f (i+1)) k + f (2*k)=f 0 := by
  induction k with
  | zero => simp [pares]
  | succ k ih =>
    have h := p (2*k)
    have u := p (2*k+1)
    simp only [pares,Nat.mul_succ]
    rw [show 2*k+2=2*k+1+1 by omega]
    omega

theorem inversa (f : Nat → Nat) (p : ∀ i, f (i+1)≤f i) (k : Nat) (h : f (2*k)=0) :
    pares f k + pares (fun i => f (i+1)) k=f 0 := by
  simpa [h] using telescopio f p k

theorem orden (f g : Nat → Nat) (q : ∀ i, g (i+1)≤g i)
    (p : ∀ i, f (i+1)+g i≤f i+g (i+1)) (k : Nat) : pares g k≤pares f k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have := q (2*k)
    have := p (2*k)
    simp only [pares]
    omega

theorem margen :
    3524032414*(121479*10^10-13991929350*28672)<28672*10^20 := by decide

theorem extremo : 3*2048^7 < 2*2187^7 := by decide

end ContinuacionTernaria
#print axioms ContinuacionTernaria.telescopio
#print axioms ContinuacionTernaria.inversa
#print axioms ContinuacionTernaria.orden
#print axioms ContinuacionTernaria.margen
#print axioms ContinuacionTernaria.extremo
