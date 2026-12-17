/- Cota por la cola binomial con peso lineal. -/
import SumaBinomial
namespace LongitudBinomial
open Salidas PalabrasExcursion TiempoTecho SumaParidades SumaBinomial LongitudAcotada
variable {n x h q : Nat}

def cargo (q w : Nat) := w+1-q
def limite (h q : Nat) := total h (cargo q)+3*h*h

theorem cobrar (f : Nat → Nat) (n q : Nat) :
    suma f n+n≤q*n+suma (fun i => cargo q (f i)) n := by
  induction n with
  | zero => simp [suma]
  | succ n ih =>
    rw [suma,suma,Nat.mul_succ]
    unfold cargo at *
    omega

theorem longitud (g : 0<x) (b : x<2^h) (p : ∀ i, i<n → iterar i x<2^h)
    (d : Distintos x n) (s : 3^q≤2^h) : n≤LongitudBinomial.limite h q := by
  have a := BalanceImpares.peso g b p d s
  have t := BalanceImpares.ventanas n x h
  have y := cobrar (fun i => cuenta h (iterar i x)) n q
  have v := inyectiva (g:=fun i => iterar i x) (fun x => cargo q (cuenta h x)) p d
  rw [naturales h (cargo q)] at v
  unfold LongitudBinomial.limite
  rw [Nat.mul_assoc 2] at a
  rw [Nat.mul_assoc 3]
  omega

end LongitudBinomial
#print axioms LongitudBinomial.cobrar
#print axioms LongitudBinomial.longitud
