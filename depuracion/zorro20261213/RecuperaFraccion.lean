/- Una cota para todos los horizontes a partir de recuperaciones en plazo finito.
   El objetivo g,v representa la altura 3^v/2^g. -/
import FraccionEnPie
namespace RamaImpar.Fraccion
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

def toca (g v h w : Nat) : Nat → Nat
  | 0 => if 2^h*3^v≤2^g*3^w then 1 else 0
  | t+1 => if 2^h*3^v≤2^g*3^w then 2^(t+1)
           else if 2^h≤3^w then toca g v (h+1) w t + toca g v (h+1) (w+1) t else 0

theorem maximo (g v h w t : Nat) : toca g v h w t ≤ 2^t := by
  induction t generalizing h w with
  | zero => rw [toca]; split <;> simp
  | succ t ih =>
    rw [toca]
    split
    · exact Nat.le_refl _
    split
    · rw [Nat.pow_succ]
      have := ih (h+1) w
      have := ih (h+1) (w+1)
      omega
    · exact Nat.zero_le _

theorem recupera (g v h w t k : Nat) :
    toca g v h w t * vivas g v k ≤ 2^t * vivas h w k := by
  induction t generalizing h w k with
  | zero =>
    rw [toca,Nat.pow_zero,Nat.one_mul]
    split
    · rename_i e
      rw [Nat.one_mul]
      exact domina e k
    · simp
  | succ t ih =>
    rw [toca]
    split
    · rename_i e
      exact Nat.mul_le_mul_left _ (domina e k)
    split
    · rename_i a
      cases k with
      | zero =>
        rw [vivas,vivas,if_pos a]
        have := maximo g v (h+1) w t
        have := maximo g v (h+1) (w+1) t
        rw [Nat.pow_succ]
        split <;> simp <;> omega
      | succ k =>
        conv => rhs; rw [vivas, if_pos a]
        apply Nat.le_trans (Nat.mul_le_mul_left _ (quitaUna _ _ _))
        rw [←Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_assoc,Nat.add_mul,Nat.pow_succ',
            Nat.mul_assoc 2 (2^t),Nat.mul_add (2^t)]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add (ih _ _ _) (ih _ _ _))
    · simp

theorem cambia {w v A B : Nat} (e : B*2^80≤A*toca 25 v 25 w 80) (k : Nat) :
    B*vivas 25 v k ≤ A*vivas 25 w k := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n:=80))
  rw [←Nat.mul_assoc,Nat.mul_comm (2^80) B,←Nat.mul_assoc,Nat.mul_comm (2^80) A,
      Nat.mul_assoc A]
  apply Nat.le_trans (Nat.mul_le_mul_right _ e)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (recupera _ _ _ _ _ _)

/- La tabla de partida se obtiene por dos enumeraciones externas.
   Se mantienen sólo los enlaces que estaban presentes hasta el paso 25. -/
def total25 (k : Nat) :=
  353195*vivas 25 16 k + 673170*vivas 25 17 k + 511005*vivas 25 18 k +
  275115*vivas 25 19 k + 111600*vivas 25 20 k + 34085*vivas 25 21 k +
  7655*vivas 25 22 k + 1195*vivas 25 23 k + 115*vivas 25 24 k + 5*vivas 25 25 k

def previas25 (k : Nat) :=
  191912*vivas 25 16 k + 114143*vivas 25 17 k + 38035*vivas 25 18 k +
  8930*vivas 25 19 k + 2730*vivas 25 20 k + 1005*vivas 25 21 k +
  270*vivas 25 22 k + 45*vivas 25 23 k

theorem cuatroPorCiento (k : Nat) : total25 k ≤ 25*previas25 k := by
  have a : 51865*vivas 25 19 k ≤ 3894366*vivas 25 16 k := cambia (by decide +kernel) k
  have b : 2442*vivas 25 20 k ≤ 550239*vivas 25 16 k := cambia (by decide +kernel) k
  have c : 40908*vivas 25 20 k ≤ 1642162*vivas 25 17 k := cambia (by decide +kernel) k
  have d : 4420*vivas 25 21 k ≤ 538243*vivas 25 17 k := cambia (by decide +kernel) k
  have e : 4540*vivas 25 21 k ≤ 156472*vivas 25 18 k := cambia (by decide +kernel) k
  have f : 905*vivas 25 22 k ≤ 95028*vivas 25 18 k := cambia (by decide +kernel) k
  have g : 70*vivas 25 23 k ≤ 22918*vivas 25 18 k := cambia (by decide +kernel) k
  have h : 115*vivas 25 24 k ≤ 119069*vivas 25 18 k := cambia (by decide +kernel) k
  have i : 5*vivas 25 25 k ≤ 16754*vivas 25 18 k := cambia (by decide +kernel) k
  unfold total25 previas25
  omega

#print axioms recupera
#print axioms cambia
#print axioms cuatroPorCiento
end RamaImpar.Fraccion
