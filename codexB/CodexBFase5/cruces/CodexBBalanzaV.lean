import CodexBLecturaDeLista

/- Codex B · Al variar la fila se cancelan las constantes aditivas.
   La pendiente de cualquier par de realizaciones de una palabra
   fija es 3^H/2^B, sin suponer que se eligió la misma construcción. -/
namespace CodexBBalanzaV
open Salidas Reinicios CodexBArranque CodexBNudoDeV CodexBUltimoBrazo
open CodexBEnlaceDeV CodexBListaLibre CodexBLecturaDeLista CodexBRachaDeEnlace
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y z u v w r s b h k p a t : ℕ} {L : List ℕ}

def Balance (b h x y z w : ℕ) := 3^h*x+2^b*w=3^h*z+2^b*y

theorem pega (m : Balance b h x y u v) (n : Balance k p y z v w) :
    Balance (b+k) (h+p) x z u w := by
  unfold Balance at *
  apply Nat.add_right_cancel (m:=3^p*2^b*v)
  calc
    _ = 3^p*(3^h*x+2^b*v)+2^(b+k)*w := by rw [pow_add];ring
    _ = 3^(h+p)*u+2^b*(3^p*y+2^k*w) := by rw [m,pow_add,pow_add];ring
    _ = _ := by rw [n,pow_add];ring

theorem un_paso (m : Nudo r s x y) (n : Nudo r s z w) :
    Balance (bitsV s) (tritosV r) x y z w := by
  have e := m.2.2
  have f := n.2.2
  have c : 3^peso 16 r*x+2^16*iterar 16 z=3^peso 16 r*z+2^16*iterar 16 x := by
    rw [origen m.1,origen n.1]
    have g (i : ℕ) : iterar 16 (P r i)=iterar 16 r+3^peso 16 r*(9*i) := by
      rw [show P r i=r+2^16*(9*i) by rw [P];ring,(alzar _ _ _).1]
    rw [g,g,P,P];ring
  rw [Racha,V] at e f
  unfold Balance bitsV tritosV
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
  apply Nat.add_right_cancel (m:=2^16*2^64*(2^baja s+1))
  calc
    _ = 3^64*(3^peso 16 r*x)+2^16*(2^64*(2^baja s*(3*w+1)+1)) := by
      rw [pow_add 3 63,pow_add 2 (16+64),pow_add 2 16];ring
    _ = 3^64*(3^peso 16 r*x+2^16*iterar 16 z)+3^64*2^16 := by rw [←f];ring
    _ = 3^64*(3^peso 16 r*z)+2^16*(2^64*(2^baja s*(3*y+1)+1)) := by rw [c,←e];ring
    _ = _ := by rw [pow_add 3 63,pow_add 2 (16+64),pow_add 2 16];ring

theorem tira (m : Tira s r L x y) (n : Tira s r L z w) :
    Balance (B s L) (H r L) x y z w := by
  induction L generalizing x z r with
  | nil =>
    rw [Tira] at m n
    rw [B,H]
    exact un_paso m n
  | cons t l ih =>
    rw [Tira] at m n
    obtain ⟨u,e,g⟩ := m
    obtain ⟨v,f,h⟩ := n
    rw [B,H]
    exact pega (un_paso e f) (ih g h)

theorem quita (m : Balance b h (P r x) (P s y) (P r z) (P s w)) :
    Balance b h x y z w := by
  unfold Balance P at m
  simp only [mul_add,←mul_assoc] at m
  rw [add_add_add_comm,add_add_add_comm (3^h*r) (3^h*589824*z)] at m
  have t := Nat.add_left_cancel m
  rw [mul_comm _ 589824,mul_comm (2^b) 589824,mul_assoc,mul_assoc,←mul_add,
    mul_assoc,mul_assoc,←mul_add] at t
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<589824) t

end CodexBBalanzaV
#print axioms CodexBBalanzaV.un_paso
#print axioms CodexBBalanzaV.tira
#print axioms CodexBBalanzaV.quita
