/- El centro lee L impares más tras 29. Una llegada a su altura requiere
   compensar el exceso de peso con exactamente el mismo número de pares. -/
import RigidezTabla
import SalidaVeintinueve
import RamaSalida
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 3000000
attribute [local irreducible] iterar peso T

theorem errorPares (h x : Nat) :
    2^h*(iterar h x+1) ≤ 3^(peso h x)*(x+2^(h-peso h x)) ∧
    (2^h*(iterar h x+1)=3^(peso h x)*(x+1) → peso h x=h) := by
  induction h with
  | zero => simp [iterar,peso]
  | succ h ih =>
    rw [(ultimo h x).1,(ultimo h x).2,Nat.pow_add 3,Nat.pow_succ 2 h, Nat.mul_assoc]
    have c := cantidad h x
    rcases marcha (iterar h x) with ⟨l,e⟩|⟨l,e⟩
    · have q := (errorAumentado h x).1
      have t : 2^h ≤ 3^(peso h x)*2^(h-peso h x) := by
        have a := Nat.mul_le_mul_right (2^(h-peso h x))
          (Nat.pow_le_pow_left (by decide : 2≤3) (peso h x))
        rwa [←Nat.pow_add,Nat.add_sub_of_le c] at a
      rw [l,Nat.add_zero (peso h x),Nat.pow_zero,Nat.mul_one,
          show 2*(T (iterar h x)+1)=iterar h x+1+1 by omega,
          show h+1-peso h x=h-peso h x+1 by omega,Nat.pow_succ 2 (h-peso h x)]
      have p := Nat.two_pow_pos h
      constructor <;> grind
    · rw [l,Nat.add_sub_add_right,Nat.pow_one,
          show 2*(T (iterar h x)+1)=3*(iterar h x+1) by omega]
      constructor <;> grind

theorem compensar {h d z y : Nat} (r : 2^h ∣ z+1)
    (m : iterar h z=iterar h y) (e : h=peso h y+d) :
    3^d*(z+1) ≤ y+2^d ∧ (3^d*(z+1)=y+1 → d=0) := by
  obtain ⟨q,hq⟩ := r
  have u : 2^h*(iterar h y+1)=3^(peso h y)*(3^d*(z+1)) := by
    rw [←m,unos hq,hq,←Nat.mul_assoc (3^peso h y) _ (2^h*q),←Nat.pow_add,←e]
    ac_rfl
  have c := errorPares h y
  rw [u,show h-peso h y=d by omega] at c
  constructor
  · exact Nat.le_of_mul_le_mul_left c.1 (Nat.pow_pos (by decide))
  · intro l
    have := c.2 (by rw [l])
    omega

theorem pesoUnos {h x : Nat} (r : 2^h ∣ x+1) : peso h x=h := by
  have b := (racha _ _).mpr r
  clear r
  induction h with
  | zero => simp [peso]
  | succ h ih =>
    rw [(ultimo h x).2,ih (fun i hi => b i (by omega)),b h (by omega)]

theorem firmaObliga {x y i L : Nat} (a : (x+1)%2^29=474728107)
    (b : 3^i*(y+1)=3^6*(x+1)) (r : 2^L ∣ iterar 29 x+1)
    (m : iterar (29+L) x=iterar (29+L) y)
    (w : peso (29+L) y+6=peso (29+L) x+i) : i=5 ∨ i=6 := by
  have ax := conserva29 a (by decide)
  have x1 : peso 29 x=6 := ax.1.trans sitio29.1
  have x2 : aditivo29 x=1815560973 := ax.2.trans sitio29.2
  have t := tabla29 (reducir29 a b)
  rw [sumaPesos,sumaPesos 29 L x,pesoUnos r,x1] at w
  rw [Salidas.sumar, Salidas.sumar 29 L y] at m
  let v := peso 29 y
  let d := v-i
  have c := cantidad L (iterar 29 y)
  have h : L=peso L (iterar 29 y)+d := by unfold d v; omega
  have vd : v=d+i := by unfold d v; omega
  have u := compensar r m h
  have ax1 := dato29 x
  have ay1 := dato29 y
  rw [x1,x2] at ax1
  have l : 3^(peso 29 y)*(y+1)=3^d*(3^6*(x+1)) := by
    rw [← b, ←Nat.mul_assoc,←Nat.pow_add, ←vd]
  rw [l] at ay1
  have z := congrArg (fun t => 3^d*t) ax1
  rw [Nat.mul_add (3^d), Nat.mul_left_comm (3^d) (2^29)] at z
  change fuera29 i v (aditivo29 y) at t
  rcases t with g|g|g|g|⟨g,j⟩
  · exact Or.inl g
  · exact Or.inr g
  · omega
  · change aditivo29 y+2^29*2^d≤3^d*1815560973 at g
    omega
  · change aditivo29 y=3^d*1815560973 at j
    have := u.2 (by omega)
    omega

#print axioms errorPares
#print axioms compensar
#print axioms pesoUnos
#print axioms firmaObliga
end RamaImpar
