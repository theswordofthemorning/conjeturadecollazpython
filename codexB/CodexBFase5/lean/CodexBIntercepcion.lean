import CodexBReservaPrecio

/- Codex B · Intercepto máximo al fijar solamente k tritos del destino.
   El cálculo acota simultáneamente todos sus levantamientos positivos. -/
namespace CodexBIntercepcion
open Salidas Reinicios PrecioCamino PrecioInverso
variable {x y v k d e i : ℕ}

def tope : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d+1, 0, _ => 3^(d+1)-2^(d+1)
  | d+1, k+1, y =>
    if y%3=2 then max (tope d (k+1) (2*y))
      (2^d+3*tope d k ((2*y-1)/3))
    else tope d (k+1) (2*y)

theorem cota (d k y v : ℕ) :
    2^d*(y+3^k*v) ≤ minimo d (y+3^k*v)+tope d k y := by
  induction d generalizing k y v with
  | zero => simp [minimo,tope]
  | succ d ih =>
    cases k with
    | zero =>
      obtain ⟨a,g,t⟩ := logrado (d+1) (y+3^0*v)
      have b := CodexBMaximo.techo (d+1) a
      rw [g,←t,mul_add _ _ 1,mul_one] at b
      rw [tope]
      omega
    | succ k =>
      have m : (y+3^(k+1)*v)%3=y%3 := by rw [pow_succ',mul_assoc];omega
      have t : 2*(y+3^(k+1)*v)=2*y+3^(k+1)*(2*v) := by ring
      have a := ih (k+1) (2*y) (2*v)
      rw [←t,←mul_assoc,←pow_succ] at a
      rw [minimo,tope,m]
      split
      · rename_i h
        have f : (2*(y+3^(k+1)*v)-1)/3=(2*y-1)/3+3^k*(2*v) := by
          rw [pow_succ',mul_assoc,mul_comm 2 v,←mul_assoc (3^k)];omega
        have b := ih k ((2*y-1)/3) (2*v)
        rw [←f] at b
        have j : 3*((2*(y+3^(k+1)*v)-1)/3)+1=2*(y+3^(k+1)*v) := by
          rw [pow_succ',mul_assoc];omega
        have q := congrArg (fun z=>2^d*z) j
        rw [mul_add _ _ 1,mul_one,mul_left_comm (2^d) 3,
          ←mul_assoc (2^d) 2,←pow_succ] at q
        omega
      exact a

theorem cong (g : k≤i) (d y v : ℕ) :
    2^d*(y+3^i*v)≤minimo d (y+3^i*v)+tope d k y := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [pow_add,mul_assoc]
  exact cota _ _ _ _

end CodexBIntercepcion

#print axioms CodexBIntercepcion.cota
#print axioms CodexBIntercepcion.cong
