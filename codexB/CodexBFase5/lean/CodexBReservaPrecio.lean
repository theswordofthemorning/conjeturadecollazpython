import CodexBMaximo
import CodexBReservaCaja

/- Codex B · Estabilidad de un precio mínimo durante una racha impar.
   El certificado examina las bandas de F4 con un reloj fijo a la izquierda. -/
namespace CodexBReservaPrecio
open Salidas Reinicios PrecioCamino PrecioInverso
variable {d i y x v k s n e a z : ℕ}

def Reserva (d y : ℕ) := ∀ e z, RelojPar.banda e y z →
    3^e*minimo d y ≤ minimo d z

theorem traslada (d y v : ℕ) :
    minimo d (y+3^d*v)=minimo d y+2^d*(3^d*v) := by
  induction d generalizing y v with
  | zero => simp [minimo]
  | succ d ih =>
    have h : (y+3^(d+1)*v)%3=y%3 := by rw [pow_succ',mul_assoc];omega
    have c : 2*(y+3^(d+1)*v)=2*y+3^d*(6*v) := by rw [pow_succ];ring
    rw [minimo,minimo,h,c,ih]
    split
    · rename_i p
      have g : (2*(y+3^(d+1)*v)-1)/3=(2*y-1)/3+3^d*(2*v) := by
        rw [pow_succ',mul_assoc,mul_comm 2 v,←mul_assoc (3^d)]
        omega
      rw [c] at g
      rw [g,ih,pow_succ,pow_succ]
      have q : 2^d*(3^d*(6*v))=2^d*2*(3^d*3*v) := by ring
      have b : 3*(2^d*(3^d*(2*v)))=2^d*2*(3^d*3*v) := by ring
      rw [q, mul_add 3,b,min_add_add_right]
    rw [pow_succ,pow_succ]
    ring

theorem amplia (_p : 0<y) (h : Reserva d y) (v : ℕ) :
    Reserva d (y+3^d*v) := by
  intro e z c
  let t := 3^d*(3^e*v)
  have w : 3^e*(y+3^d*v+1)=3^e*(y+1)+t := by unfold t;ring
  unfold RelojPar.banda at c
  have l : 2^e≤3^e*(y+1) :=
    (Nat.pow_le_pow_left (show (2:ℕ)≤3 by decide) e).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have m : RelojPar.banda e y (z-t) := by unfold RelojPar.banda;omega
  have j := h _ _ m
  have f := traslada d (z-t) (3^e*v)
  change minimo d (z-t+t)=_ at f
  rw [Nat.sub_add_cancel (by omega)] at f
  rw [traslada,f,mul_add]
  exact Nat.add_le_add j (by ring_nf;exact le_rfl)

/-- Bajar hasta la fecha d con el visitante exacto y descontar sus
    últimos pasos pares mediante la banda correspondiente. -/
theorem piso (h : Reserva d y) (q : y+1=2^s*v)
    (f : iterar (d+s) x=iterar s y) : 3^s*minimo d y≤bruto (d+s) x := by
  rw [sumar] at f
  have g := RelojPar.estrecha q f
  have m := h _ _ g
  have u := menor d x
  have a := Nat.mul_le_mul_left (3^peso s (iterar d x)) (m.trans u)
  rw [←mul_assoc,←pow_add,Nat.add_sub_of_le (Cota.tope _ _)] at a
  rwa [ultimo]

theorem conserva (h : Reserva d y) (q : 2^s∣y+1) :
    minimo (d+s) (iterar s y)=3^s*minimo d y := by
  obtain ⟨v,k⟩ := q
  obtain ⟨x,f,t⟩ := logrado (d+s) (iterar s y)
  obtain ⟨u,r,g⟩ := logrado d y
  have a := menor (d+s) u
  rw [sumar,r,ultimo,r,←g] at a
  have b := Nat.mul_le_mul_right (minimo d y)
    (Nat.pow_le_pow_right (show 0<3 by decide) (Cota.tope s y))
  exact le_antisymm (a.trans b) (by rw [t];exact piso h k f)

theorem ganadora (h : Reserva d y) (q : 2^s∣y+1) (f : iterar d x=y)
    (g : bruto d x=minimo d y) :
    iterar (d+s) x=iterar s y ∧ bruto (d+s) x=minimo (d+s) (iterar s y) := by
  refine ⟨by rw [sumar,f],?_⟩
  obtain ⟨v,k⟩ := q
  have p : 0<v := by
    by_contra! a
    rw [show v=0 by omega,mul_zero] at k
    omega
  have t := (CodexBMaximo.todos_impares s v p).2
  rw [show 2^s*v-1=y by omega] at t
  rw [ultimo,f,g,t,conserva h ⟨v,k⟩]

end CodexBReservaPrecio

#print axioms CodexBReservaPrecio.traslada
#print axioms CodexBReservaPrecio.amplia
#print axioms CodexBReservaPrecio.conserva
#print axioms CodexBReservaPrecio.ganadora
