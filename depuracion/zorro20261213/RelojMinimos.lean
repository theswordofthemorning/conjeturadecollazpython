/- En fechas cortas, el menor origen que visita un blanco grande
   alcanza la mayor ganancia multiplicativa entre esas visitas. -/
import AntesDelEvento
namespace RelojMinimos
open Salidas PalabrasExcursion
variable {L x y i j : Nat}

theorem peso (i x : Nat) : cuenta i x≤i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => rw [BalanceImpares.anadir]; omega

theorem separacion {A B u v : Nat} (h : v+i≤L) (r : A≤L)
    (s : x≤y) (p : 3^B*2^u*y<3^A*2^v*(x+2^i)) (t : 6^L≤x) :
    3^B*2^u≤3^A*2^v := by
  apply Nat.le_of_not_lt
  intro f
  have a : 3^A*2^v*2^i≤x := by
    rw [Nat.mul_assoc,← Nat.pow_add]
    refine Nat.le_trans ?_ t
    rw [show 6=3*2 by decide,Nat.mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) r)
      (Nat.pow_le_pow_right (by decide) h)
  have b := Nat.mul_le_mul (Nat.succ_le_of_lt f) s
  rw [Nat.succ_mul] at b
  rw [Nat.mul_add] at p
  omega

theorem maximo (p : iterar i x=iterar j y) (s : x≤y) (u : i≤L) (v : j≤L) (t : 6^L≤x) :
    3^(cuenta j y)*2^i≤3^(cuenta i x)*2^j := by
  let b := min i j
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show b≤i by unfold b; omega)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show b≤j by unfold b; omega)
  have n := CapasPrefijos.multiplicador j y
  rw [← p] at n
  have w : 3^(cuenta j y)*2^a*y<3^(cuenta i x)*2^d*(x+2^i) := by
    calc
      _ = 2^a*(3^(cuenta j y)*y) := by ac_rfl
      _ ≤ 2^a*(2^j*iterar i x) := Nat.mul_le_mul_left _ n
      _ = 2^d*(2^i*iterar i x) := by
        rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.pow_add,← Nat.pow_add,
          show a+j=d+i by omega]
      _ < 2^d*(3^(cuenta i x)*(x+2^i)) :=
        Nat.mul_lt_mul_of_pos_left (RetornoExcursion.final i x) (Nat.pow_pos (by decide))
      _ = _ := by ac_rfl
  have g := separacion (by unfold b at *; omega : d+i≤L) (Nat.le_trans (peso i x) u) s w t
  calc
    _ = 2^b*(3^(cuenta j y)*2^a) := by
      rw [ha,Nat.pow_add]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ g
    _ = _ := by rw [hd,Nat.pow_add]; ac_rfl

end RelojMinimos
#print axioms RelojMinimos.peso
#print axioms RelojMinimos.separacion
#print axioms RelojMinimos.maximo
