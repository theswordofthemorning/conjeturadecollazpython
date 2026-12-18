import Salidas

/-! En el tramo que sigue al impar de corte se trabaja con un entero
formal. El primer lema transfiere la legalidad desde el sitio físico.
Los demás son los dos desenlaces, según la longitud del primer tramo. -/
namespace Proteccion
set_option maxHeartbeats 1200000

/-- De x a v por inversión, con l pares y d impares. -/
inductive Inv : Int → Nat → Nat → Int → Prop where
  | fin (x : Int) : Inv x 0 0 x
  | par {x v l d} : Inv (2*x) l d v → Inv x (l+1) d v
  | impar {x u v l d} : 3*u+1=2*x → Inv u l d v → Inv x l (d+1) v

/-- Las d cifras ternarias cubren las d divisibilidades necesarias. -/
theorem traslado {x v : Int} {l d : Nat} (p : Inv x l d v)
    (z m : Int) (e : x=z+3^d*m) : ∃ u, Inv z l d u := by
  induction p generalizing z m with
  | fin => exact ⟨z,.fin _⟩
  | @par x v l d _ ih =>
    have a : 2*x = 2*z + 3^d*(2*m) := by
      rw [e, Int.mul_add, ←Int.mul_assoc 2,Int.mul_comm 2 (3^d),Int.mul_assoc]
    obtain ⟨u,q⟩ := ih _ _ a
    exact ⟨u,.par q⟩
  | @impar x u v l d h _ ih =>
    let w := u - 3^d*(2*m)
    have a : 3*w+1=2*z := by
      dsimp [w]
      rw [Int.mul_sub, ←Int.mul_assoc 3, ←Int.pow_succ' 3,
        ←Int.mul_assoc (3^(d+1)), Int.mul_comm _ 2, Int.mul_assoc]
      omega
    obtain ⟨b,q⟩ := ih w (2*m) (by dsimp [w]; omega)
    exact ⟨b,.impar a q⟩

theorem cero {z v : Int} {l d : Nat} (p : Inv z l d v) (h : z=0) :
    d=0 := by
  induction p with
  | fin => rfl
  | par _ ih => exact ih (by omega)
  | impar a _ _ => omega

theorem contraccion {z v : Int} {l d : Nat} (p : Inv z l d v)
    (a : z≠0) (b : z≠-1) :
    4^d ≤ 2^l*3^d*z.natAbs := by
  induction p with
  | fin => simp; omega
  | @par z v l d _ ih =>
    have h := ih (by omega) (by omega)
    rw [show (2*z).natAbs=2*z.natAbs by omega] at h
    rw [Nat.pow_succ]
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
  | @impar z u v l d e _ ih =>
    have h := ih (by omega) (by omega)
    have g : 4*u.natAbs≤3*z.natAbs := by omega
    calc
      _ = 4*4^d := Nat.pow_succ'
      _ ≤ 4*(2^l*3^d*u.natAbs) := Nat.mul_le_mul_left _ h
      _ = (2^l*3^d)*(4*u.natAbs) := by ac_rfl
      _ ≤ (2^l*3^d)*(3*z.natAbs) := Nat.mul_le_mul_left _ g
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

theorem fuerza {x z m v : Int} {l d : Nat} (p : Inv x l d v)
    (e : x=z+3^d*m) (a : 0<d) (b : 2^l*3^d*z.natAbs<4^d) :
    z= -1 := by
  obtain ⟨u,q⟩ := traslado p z m e
  by_cases c : z=0
  · have := cero q c
    omega
  apply Classical.byContradiction
  intro h
  have := contraccion q c h
  omega

/-- El corte en k+j, j no negativo, lleva al nivel j. -/
theorem nivel (j x y : Nat) (h : x+1=2^j*(y+1)) :
    Salidas.iterar j x + 1 = 3^j*(y+1) := by
  induction j generalizing x y with
  | zero => simpa [Salidas.iterar] using h
  | succ j ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at h
    have g : Salidas.T x+1=3*(2^j*(y+1)) := by
      unfold Salidas.T
      split <;> omega
    rw [Salidas.iterar, ih _ (3*y+2) (by
      rw [show 3*y+2+1=3*(y+1) by omega, g]
      ac_rfl)]
    rw [show 3*y+2+1=3*(y+1) by omega, Nat.pow_succ]
    ac_rfl

/-- Numerador aditivo e. El término en −1 es e−3^w. -/
inductive Palabra : Nat → Nat → Int → Prop where
  | inicio : Palabra 0 0 0
  | par {k w e} : Palabra k w e → Palabra (k+1) w e
  | impar {k w e} : Palabra k w e → Palabra (k+1) (w+1) (3*e+2^k)

def Admisible (k b : Nat) (V : Int) :=
  ∀ w e, Palabra k w e → e-3^w=V → w≤b

/-- En el corte adelantado, si el término formal es −1 no se gastó
ningún impar extra y el sitio es el centro de la racha. -/
theorem adelantado {k b f : Nat} {V y Y u q e : Int}
    (a : Admisible k b V) (p : Palabra k (b+f) e)
    (h : 2^k*y=3^b*(Y+1)+V) (g : 2^k*y=3^(b+f)*u+e)
    (c : Y+1=3^f*q) (z : u=q-1) : f=0 ∧ u=Y := by
  rw [c, ←Int.mul_assoc, ←Int.pow_add] at h
  rw [z, Int.mul_sub, Int.mul_one] at g
  have m := a _ _ p (by omega)
  have r : f=0 := by omega
  rw [r] at c
  simp at c
  exact ⟨r,by omega⟩

#print axioms traslado
#print axioms contraccion
#print axioms fuerza
#print axioms nivel
#print axioms adelantado
end Proteccion
