/- Los índices están en [N,2N), con el de destino estrictamente menor. -/
import PesoEnlace
namespace FranjaEnlace
open Salidas TresUnos EntradaDirecta MagnitudEnlace PesoEnlace

def Lado (k a e : Nat) := (e=0 ∧ a=9*k+2) ∨ (e=2 ∧ a=81*k+20)

theorem cota {k m a b e f j N : Nat} (x : Lado k a e) (y : Lado m b f)
    (l : N≤m) (s : m<k) (g : k<2*N) (h : iterar j a=b)
    (w : ∀ i, i≤j → 16384≤iterar i a) :
    3^(peso j a+e)<2^j*3^f ∧
    (49152-peso j a)*(2^j*3^f)<98304*3^(peso j a+e) := by
  have z : 3^e*(9*k+1)≤a+1 ∧ a<3^e*(2*(9*N)) := by
    rcases x with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have v : b+1<3^f*(9*k+1) ∧ 3^f*(9*N)≤b := by
    rcases y with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have u := techo j a
  have t := MagnitudEnlace.cota w
  rw [h] at u t
  rw [Nat.pow_add]
  constructor
  · have q := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left _ z.1) u)
      (Nat.mul_lt_mul_of_pos_left v.1 (Nat.pow_pos (by decide)))
    rw [← Nat.mul_assoc,← Nat.mul_assoc] at q
    exact Nat.lt_of_mul_lt_mul_right q
  have q := Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ v.2)) t)
      (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left z.2
        (Nat.pow_pos (by decide))) (by decide))
  rw [Nat.mul_left_comm (2^j),← Nat.mul_assoc (2^j),← Nat.mul_assoc (49152-peso j a),
      ← Nat.mul_assoc (3^(peso j a)),Nat.mul_left_comm _ 2 (9*N),← Nat.mul_assoc 49152 2,
      ← Nat.mul_assoc 98304] at q
  exact Nat.lt_of_mul_lt_mul_right q

theorem peso_fijo {k m a b e f j N : Nat} (x : Lado k a e) (y : Lado m b f)
    (l : N≤m) (s : m<k) (g : k<2*N) (h : iterar j a=b) (u : j≤400)
    (w : ∀ i, i≤j → 16384≤iterar i a) :
    ∃ r, peso j a+e=r+f ∧ 2^j<2*3^r ∧ 3^r<2^j := by
  have v : 2≤j := by
    by_cases z : j≤1
    · rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
      · change a=b at h
        unfold Lado at x y; omega
      change T a=b at h
      unfold Lado at x y; unfold T at h; split at h <;> omega
    omega
  have p := cota x y l s g h w
  exact ajustar (by unfold Lado at y; omega) v u p.1 p.2

#print axioms cota
#print axioms peso_fijo
end FranjaEnlace
