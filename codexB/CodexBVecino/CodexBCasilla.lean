import CodexBTabla300

/- Codex B · Una detección en el representante vale para todo el prefijo
   binario de la progresión. q puede incorporar cualquier trito. -/
namespace CodexBCasilla
open Salidas Reinicios CodexBEnlace

theorem mismo (A : Tabla) (n s z t : Nat) :
    estado A n s (z+2^n*t)=estado A n s z := by
  induction n generalizing s z t with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,c⟩:=Reinicios.bit z n t
    simp only [estado,b,c]
    exact ih _ _ _

theorem subfamilia {A : Tabla} {n x t : Nat}
    (a : buena A) (d : x+1=2^16*t) (e : estado A n 2 (iterar 16 x)=1)
    (q : Nat) :
    let y:=x+2^(16+n)*q
    0<y-1 ∧ y-1<y ∧ iterar (16+n) (y-1)=iterar (16+n) y := by
  apply socio (A:=A) (t:=t+2^n*q) a
  · rw [Nat.add_right_comm,d,Nat.pow_add,Nat.mul_assoc,Nat.mul_add]
  rw [Nat.pow_add,Nat.mul_assoc,(Reinicios.alzar _ _ _).1,
      Nat.mul_left_comm (3^peso 16 x),mismo]
  exact e

theorem padre {A : Tabla} {n r t h : Nat} (a : buena A) (d : r+1=2^16*h)
    (e : estado A n 2 (iterar 16 (r+589824*t))=1) (q : Nat) :
    let y:=r+589824*(t+2^n*q)
    0<y-1 ∧ y-1<y ∧ iterar (16+n) (y-1)=iterar (16+n) y := by
  have f:=subfamilia a (t:=h+9*t) (by omega : r+589824*t+1=2^16*(h+9*t)) e (9*q)
  have z : r+589824*(t+2^n*q)=r+589824*t+2^(16+n)*(9*q) := by
    rw [Nat.mul_add,Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm (2^n) 9]
    omega
  dsimp only
  rw [z]
  exact f

set_option maxHeartbeats 3000000
open CodexBTabla300

theorem fecha50 (q : Nat) :
    let y:=262143+589824*(10776112454+2^34*q)
    0<y-1 ∧ y-1<y ∧ iterar 50 (y-1)=iterar 50 y :=
  padre (r:=262143) (n:=34) (h:=4) (t:=10776112454) correcta (by decide)
    (by decide +kernel) q

theorem fecha71 (q : Nat) :
    let y:=262143+589824*(22838253792937679+2^55*q)
    0<y-1 ∧ y-1<y ∧ iterar 71 (y-1)=iterar 71 y :=
  padre (r:=262143) (n:=55) (h:=4) (t:=22838253792937679) correcta (by decide)
    (by decide +kernel) q

#print axioms subfamilia
#print axioms padre
#print axioms fecha50
#print axioms fecha71
end CodexBCasilla
