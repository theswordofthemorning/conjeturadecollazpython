/- Una palabra de paridades y el resto módulo 81 distinguen los sitios
   en un intervalo de pendiente de amplitud 1/16. -/
import CicloResto
namespace Franjas.Cuenta
open Salidas Reinicios AlturaVecinas Capas Plazos Escala Umbral
set_option maxHeartbeats 6000000

def Franja (r b x : Nat) := b*r≤16*x ∧ 767*(16*x)<768*((b+1)*r)

theorem altura {r j b : Nat} (p : 0<r) (s : ∀ k≤j, r≤iterar k r)
    (e : 256*j≤r) (u : b*2^j≤16*3^peso j r) (v : 16*3^peso j r<(b+1)*2^j) :
    Franja r b (iterar j r) := by
  let A := 3^peso j r
  let B := 2^j
  let x := iterar j r
  have m : A*r≤B*x := pendiente r j
  have z : 767*r≤256*(3*r-j) := by omega
  have t := Nat.le_trans (Nat.mul_le_mul_right (B*x) z) (by
    rw [Nat.mul_assoc 256]
    exact Nat.mul_le_mul_left 256 (costo s))
  have w : 767*(B*x)≤768*(A*r) := by
    apply Nat.le_of_mul_le_mul_left _ p
    calc
      _ = (767*r)*(B*x) := by ac_rfl
      _ ≤ 256*(3*r*(A*r)) := t
      _ = _ := by rw [←Nat.mul_assoc 256,←Nat.mul_assoc 256 3]; change 768*r*(A*r)=_; ac_rfl
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos j)
    calc
      _ = b*B*r := by unfold B; ac_rfl
      _ ≤ 16*A*r := Nat.mul_le_mul_right r u
      _ = 16*(A*r) := by ac_rfl
      _ ≤ 16*(B*x) := Nat.mul_le_mul_left _ m
      _ = _ := by unfold B x; ac_rfl
  apply (Nat.mul_lt_mul_left (Nat.two_pow_pos j)).mp
  calc
    _ = 16*(767*(B*x)) := by unfold B x; ac_rfl
    _ ≤ 16*(768*(A*r)) := Nat.mul_le_mul_left _ w
    _ = 768*(16*A*r) := by ac_rfl
    _ < 768*((b+1)*B*r) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_right v p) (by decide)
    _ = _ := by unfold B; ac_rfl

theorem estrecha {r b x y L : Nat} (t : r≤1024*2^L) (u : b≤135)
    (a : Franja r b x) (d : Franja r b y) : x-y < 81*2^L := by
  have p := a.2
  have q := d.1
  have m := Nat.mul_le_mul_right r u
  have := Nat.two_pow_pos L
  rw [Nat.add_mul,Nat.one_mul] at p
  omega

theorem recuperar {r b x y L : Nat} (t : r≤1024*2^L) (u : b≤135)
    (a : Franja r b x) (d : Franja r b y)
    (e : x%81=y%81) (c : Coincide L x y) : x=y := by
  have z := identidad c
  have s : Nat.Coprime (2^L) (3^peso L y) :=
    Nat.Coprime.pow_right _ (Nat.Coprime.pow_left _ (by decide))
  have h : Nat.Coprime 81 (2^L) := Nat.Coprime.pow_right _ (by decide)
  have f : 2^L ∣ 3^peso L y*(x-y) :=
    ⟨iterar L x-iterar L y,by rw [Nat.mul_sub,Nat.mul_sub]; omega⟩
  have g : 2^L ∣ 3^peso L y*(y-x) :=
    ⟨iterar L y-iterar L x,by rw [Nat.mul_sub,Nat.mul_sub]; omega⟩
  have j := h.mul_dvd_of_dvd_of_dvd (by omega : 81 ∣ x-y) (s.dvd_of_dvd_mul_left f)
  have k := h.mul_dvd_of_dvd_of_dvd (by omega : 81 ∣ y-x) (s.dvd_of_dvd_mul_left g)
  rcases Nat.lt_trichotomy x y with v|v|v
  · exact (Nat.not_le_of_gt (estrecha t u d a) (Nat.le_of_dvd (by omega) k)).elim
  · exact v
  exact (Nat.not_le_of_gt (estrecha t u a d) (Nat.le_of_dvd (by omega) j)).elim

#print axioms altura
#print axioms estrecha
#print axioms recuperar
end Franjas.Cuenta
