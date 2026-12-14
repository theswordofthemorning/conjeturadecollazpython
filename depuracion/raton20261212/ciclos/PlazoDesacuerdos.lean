/- Si dos trayectorias aún no se reunieron al mismo tiempo, cada tramo
   fijado por la altura inicial consume al menos un desacuerdo. -/
import RotacionesCamaleonas
namespace Camaleonas
open Salidas

def siguienteAncho (B : Nat) := (65*B+40)/41

def plazoD : Nat → Nat → Nat
  | B,0 => B
  | B,s+1 => B+plazoD (siguienteAncho B) s

theorem crece_ancho (B : Nat) : 3^B≤2^(siguienteAncho B) := by
  apply (Nat.pow_le_pow_iff_left (n:=41) (by decide)).mp
  rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm B 41,Nat.pow_mul]
  have hh := Nat.pow_le_pow_left (by decide : 3^41≤2^65) B
  rw [←Nat.pow_mul 2] at hh
  exact Nat.le_trans hh (Nat.pow_le_pow_right (by decide) (by unfold siguienteAncho; omega))

theorem altura_desde_par (t x : Nat) :
    2^t*(iterar t x+1)≤3^t*(x+1) := by
  induction t generalizing x with
  | zero => simp [iterar]
  | succ t ih =>
    have hl : 2*(T x+1)≤3*(x+1) := by unfold T; split <;> omega
    have ht := Nat.mul_le_mul_left 2 (ih (T x))
    rw [Nat.mul_left_comm 2 (3^t)] at ht
    rw [Nat.pow_succ',Nat.pow_succ,iterar,Nat.mul_assoc,Nat.mul_assoc (3^t)]
    exact Nat.le_trans ht (Nat.mul_le_mul_left _ hl)

theorem ancho_nuevo {B x : Nat} (hx : x<2^B) : iterar B x<2^(siguienteAncho B) := by
  have h := Nat.le_trans (altura_desde_par B x) (Nat.mul_le_mul_left _ (show x+1≤2^B by omega))
  rw [Nat.mul_comm (3^B)] at h
  have h' := Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))
  exact Nat.lt_of_lt_of_le h' (crece_ancho B)

theorem plazo_desacuerdos {B s n x y : Nat} (hx : x<2^B) (hy : y<2^B)
    (hd : desacuerdos n x y≤s) (hn : iterar n x≠iterar n y) : n<plazoD B s := by
  induction s generalizing n B x y with
  | zero =>
    rw [plazoD]
    apply Nat.lt_of_not_ge
    intro h
    have hb : B+(n-B)=n := by omega
    have ht := desacuerdos_suma B (n-B) x y
    rw [hb] at ht
    have he := igualdad_inicial hx hy (by omega)
    exact hn (by rw [he])
  | succ s ih =>
    rw [plazoD]
    by_cases h : n<B
    · omega
    have hb : B+(n-B)=n := by omega
    have ht := desacuerdos_suma B (n-B) x y
    rw [hb] at ht
    have hp : 0<desacuerdos B x y := by
      apply Nat.pos_of_ne_zero
      intro hz
      exact hn (by rw [igualdad_inicial hx hy hz])
    have hu := ih (n:=n-B) (ancho_nuevo hx) (ancho_nuevo hy) (by omega)
      (by rw [←sumar,←sumar,hb]; exact hn)
    omega

theorem plazo_mono {B C s t : Nat} (hb : B≤C) (hs : s≤t) : plazoD B s≤plazoD C t := by
  induction t generalizing s B C with
  | zero => rw [show s=0 by omega,plazoD,plazoD]; exact hb
  | succ t ih =>
    cases s with
    | zero => rw [plazoD,plazoD]; omega
    | succ s =>
      rw [plazoD,plazoD]
      exact Nat.add_le_add hb (ih (by unfold siguienteAncho; omega) (by omega))

theorem plazo_doble (s B : Nat) : plazoD (2*B) s≤2*plazoD B s := by
  induction s generalizing B with
  | zero => simp [plazoD]
  | succ s ih =>
    rw [plazoD,plazoD,Nat.mul_add]
    apply Nat.add_le_add_left
    exact Nat.le_trans (plazo_mono (by unfold siguienteAncho; omega :
      siguienteAncho (2*B)≤2*siguienteAncho B) (Nat.le_refl _)) (ih _)

theorem plazo_ciclo {n x y b r : Nat} (hr : Rotacion n x y)
    (hx : x<2^b) (hs : 3^(desacuerdos n x y/2)≤2^r) :
    n<plazoD (b+r) (desacuerdos n x y) := by
  have hu := Nat.le_trans (cociente_rotacion hr)
    (Nat.mul_le_mul hs (show x+1≤2^b by omega))
  rw [Nat.mul_comm (2^r),←Nat.pow_add] at hu
  exact plazo_desacuerdos (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    hu (Nat.le_refl _) (by rw [hr.vuelta,vuelta_rotada hr]; exact hr.distinta)

#print axioms plazo_desacuerdos
#print axioms plazo_mono
#print axioms plazo_doble
#print axioms plazo_ciclo
end Camaleonas
