/- La cuenta del árbol vale para toda progresión de paso impar. -/
import UmbralAditivo
namespace CantidadAditiva
open Salidas PalabrasExcursion TiempoTecho UmbralAditivo CruceAditivo
variable {q d u v a b : Nat}

theorem binaria (h u v a b x : Nat) : visita h u v a b x≤1 := by
  induction h generalizing u v a b x with
  | zero => rw [visita]; split <;> omega
  | succ h ih =>
    rw [visita]
    split
    · omega
    split <;> exact ih _ _ _ _ _

theorem total (h u v a b d q : Nat) (g : q%2=1) :
    suma (fun i => visita h u v a b (d+q*i)) (2^h)=arbol h u v a b := by
  induction h generalizing u v a b d q with
  | zero => simp [suma,visita,arbol]
  | succ h ih =>
    by_cases p : u≤v ∧ a=0
    · simp only [visita,if_pos p,arbol,SumaParidades.constante,Nat.mul_one]
    have tramo (w : Nat) (t : w≤1) :
        suma (fun i => visita (h+1) u v a b (d+q*(2*i+w))) (2^h)=
          if (d+q*w)%2=0 then arbol h (2*u) v a (2*b)
            else arbol h (2*u) (3*v) (3*a-b) (2*b) := by
      by_cases e : (d+q*w)%2=0
      · have r (i : Nat) : visita (h+1) u v a b (d+q*(2*i+w))=
            visita h (2*u) v a (2*b) (T (d+q*w)+q*i) := by
          have := ascenso (a:=d) (q:=q) (u:=i) t
          rw [visita,if_neg p,if_pos (by omega : (d+q*(2*i+w))%2=0),
            show T (d+q*(2*i+w))=T (d+q*w)+q*i by unfold T; split <;> omega]
        simp only [r,if_pos e]
        exact ih _ _ _ _ _ _ g
      have r (i : Nat) : visita (h+1) u v a b (d+q*(2*i+w))=
          visita h (2*u) (3*v) (3*a-b) (2*b) (T (d+q*w)+3*q*i) := by
        have := ascenso (a:=d) (q:=q) (u:=i) t
        rw [visita,if_neg p,if_neg (by omega : (d+q*(2*i+w))%2≠0),
          show T (d+q*(2*i+w))=T (d+q*w)+3*q*i by rw [Nat.mul_assoc]; unfold T; split <;> omega]
      simp only [r,if_neg e]
      exact ih _ _ _ _ _ _ (by omega)
    have t := tramo 0 (by decide)
    simp only [Nat.add_zero,Nat.mul_zero] at t
    rw [Nat.pow_succ',MasaParidades.separar,t,tramo 1 (by decide),arbol,if_neg p]
    split <;> split <;> omega

theorem cruce (h u v a b d q : Nat) (g : q%2=1) (p : 0<b) :
    (a+b)*u*suma (fun i => visita h u v a b (d+q*i)) (2^h)≤4*b*v*2^h := by
  rw [total _ _ _ _ _ _ _ g]
  exact cota _ _ _ _ _ p

end CantidadAditiva
#print axioms CantidadAditiva.binaria
#print axioms CantidadAditiva.total
#print axioms CantidadAditiva.cruce
