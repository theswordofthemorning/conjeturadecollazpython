/- Una llegada a 1 módulo 3^7 requiere más de seis pares si el
   visitante ya leyó siete impares. Se invierte sólo el resto final. -/
import CuentaBloque
import RamaControl
namespace RamaImpar.PIP
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 4800000
set_option maxRecDepth 8000
attribute [local irreducible] iterar peso T

def rechaza : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | _+1, _, 0, _ => false
  | l+1, e, k+1, y =>
      (e==0 || rechaza l (e-1) (k+1) (2*y)) &&
      (y%3 != 2 || rechaza l e k ((2*y-1)/3))

theorem impide {l e k y j m t : Nat} (a : rechaza l e k y=true)
    (x : iterar j m=y+3^k*t) (c : j≤peso j m+e) (w : k≤peso j m) : False := by
  induction l generalizing e k y j t with
  | zero => simp [rechaza] at a
  | succ l ih =>
    cases k with
    | zero => simp [rechaza] at a
    | succ k =>
      simp only [rechaza,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at a
      cases j with
      | zero => simp [peso] at w
      | succ j =>
        rw [(ultimo j m).2] at c w
        rw [(ultimo j m).1,Nat.pow_succ',Nat.mul_assoc] at x
        have lim := cantidad j m
        rcases marcha (iterar j m) with ⟨u,v⟩|⟨u,v⟩
        · apply ih (a.1.resolve_left (by omega)) (t:=2*t) (j:=j) _ (by omega) (by omega)
          rw [Nat.pow_succ',Nat.mul_assoc, Nat.mul_left_comm (3^k) 2 t]
          omega
        · apply ih (a.2.resolve_left (by omega)) (t:=2*t) (j:=j) _ (by omega) (by omega)
          rw [Nat.mul_left_comm (3^k) 2 t]
          omega

theorem siete {j m t : Nat} (x : iterar j m=1+3^7*t)
    (c : j≤peso j m+6) (w : 7≤peso j m) : False :=
  impide (l:=14) (by decide +kernel) x c w

theorem exigeSiete {h p j m : Nat} (hh : 21≤h) (hp : h≤p+3)
    (u : 2^j*3^(p-peso j m)≤9*2^h) : 7≤peso j m := by
  apply Nat.le_of_not_gt
  intro b
  have v := cantidad j m
  have g : 9*2^h<2^6*3^(h-9) := by
    clear hp u
    induction hh with
    | refl => decide
    | @step h l ih =>
      change 21≤h at l
      rw [show h.succ-9=h-9+1 by omega,Nat.pow_succ,Nat.pow_succ 3]
      omega
  have w := Nat.pow_le_pow_right (n:=3) (by decide) (show h-9+(6-peso j m)≤p-peso j m by omega)
  rw [Nat.pow_add] at w
  have z := Nat.pow_le_pow_left (by decide : 2≤3) (6-peso j m)
  have z1 := Nat.le_trans (Nat.mul_le_mul_left (3^(h-9)) z) w
  have z2 := Nat.le_trans (Nat.mul_le_mul_left (2^j) z1) u
  rw [Nat.mul_left_comm (2^j), ←Nat.pow_add] at z2
  have z3 := Nat.pow_le_pow_right (n:=2) (by decide) (show 6≤j+(6-peso j m) by omega)
  have z4 := Nat.le_trans (Nat.mul_le_mul_left (3^(h-9)) z3) z2
  rw [Nat.mul_comm] at z4
  omega

theorem sinNueve {h p j m y t : Nat} (hh : 21≤h) (hp : h≤p+3)
    (x : y+1=3^5*t) : ¬Alcanza h p (9*y+10) m j := by
  rintro ⟨v,w,c⟩
  exact siete (t:=t) (by omega) (presupuesto (by omega) hp w c).2 (exigeSiete hh hp c)

#print axioms siete
#print axioms exigeSiete
#print axioms sinNueve
end RamaImpar.PIP
