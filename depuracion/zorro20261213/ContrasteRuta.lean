/- Comprobación de un relevo y dos visitas para elegir la ruta.
   T en positivos, fechas desde cero. No se presupone llegada a 1. -/
import Reinicios
namespace ContrasteRuta
open Salidas Reinicios

def pInicial (t : Nat) := 9143 + 2^37*t
def qRelevo (t : Nat) := 15429 + 27*2^33*t
def kMenor (t : Nat) := 5567 + 8*3^21*t

theorem indices (t : Nat) :
    kMenor t < pInicial t ∧ pInicial t < qRelevo t ∧
    pInicial t % 8 = 7 ∧ qRelevo t % 8 = 5 ∧
    kMenor t % 8 = 7 ∧ kMenor t % 9 ≠ 2 := by
  unfold kMenor pInicial qRelevo
  omega

theorem relevo (t : Nat) :
    iterar 4 (81*pInicial t+20) = 81*qRelevo t+20 ∧
    iterar 17 (81*qRelevo t+20) = 563033 + 8463329722368*t ∧
    iterar 30 (81*qRelevo t+20) = 9*kMenor t+2 := by
  have a := (alzar 4 740603 (81*2^33*t)).1
  have b := (alzar 17 1249769 (81*27*2^16*t)).1
  have c := (alzar 30 1249769 (81*27*8*t)).1
  have i : iterar 4 740603=1249769 ∧ peso 4 740603=3 := by decide +kernel
  have j : iterar 17 1249769=563033 ∧ peso 17 1249769=10 := by decide +kernel
  have r : iterar 30 1249769=50105 ∧ peso 30 1249769=16 := by decide +kernel
  rw [i.1, i.2, show 740603+2^4*(81*2^33*t)=81*pInicial t+20 by
    unfold pInicial; omega] at a
  rw [j.1, j.2, show 1249769+2^17*(81*27*2^16*t)=81*qRelevo t+20 by
    unfold qRelevo; omega] at b
  rw [r.1, r.2, show 1249769+2^30*(81*27*8*t)=81*qRelevo t+20 by
    unfold qRelevo; omega] at c
  unfold pInicial qRelevo kMenor at *
  omega

#print axioms indices
#print axioms relevo

def visita (p q d : Nat) : Prop :=
  q < p ∧ q % 8 = 5 ∧ p % 27 = 3 ∧
  iterar d (81*q+20) = 72*p+17 ∧
  iterar (d+3) (81*q+20) = 81*p+20

theorem final (p : Nat) : iterar 3 (72*p+17) = 81*p+20 := by
  rw [iterar, paso (108*p+26) (by omega), iterar, paso (54*p+13) (by omega),
    iterar, paso (81*p+20) (by omega), iterar]

theorem levantar (p q d w t : Nat) (menor : q < p) (elegido : q % 8 = 5)
    (resto : p % 27 = 3) (impares : 1 ≤ w)
    (pendiente : 2^(d+3) ≤ 3^(w+2))
    (sitio : iterar d (81*q+20) = 72*p+17) (cuenta : peso d (81*q+20) = w) :
    visita (p+3^(w+2)*t) (q+2^(d+3)*t) d := by
  have e : 81*(q+2^(d+3)*t)+20 = (81*q+20)+2^d*(648*t) := by
    rw [Nat.pow_add, Nat.mul_add, Nat.mul_assoc (2^d),
        Nat.mul_left_comm 81 (2^d), ← Nat.mul_assoc 81, show 81*2^3=648 by decide]
    omega
  have f : iterar d (81*(q+2^(d+3)*t)+20) = 72*(p+3^(w+2)*t)+17 := by
    rw [e, (alzar d (81*q+20) (648*t)).1, sitio, cuenta, Nat.pow_add,
        Nat.mul_add 72, Nat.mul_assoc (3^w), Nat.mul_left_comm 72 (3^w),
        ← Nat.mul_assoc 72, show 72*3^2=648 by decide]
    omega
  refine ⟨Nat.add_lt_add_of_lt_of_le menor (Nat.mul_le_mul_right t pendiente), ?_, ?_, f, ?_⟩
  · rw [Nat.pow_add, Nat.mul_comm (2^d), Nat.mul_assoc]
    omega
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le impares
    rw [show 1+a+2=3+a by omega, Nat.pow_add, Nat.mul_assoc]
    omega
  · rw [sumar, f, final]

theorem corta (t : Nat) : visita (192+243*t) (101+128*t) 4 :=
  levantar 192 101 4 3 t (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pendiente (t : Nat) : visita (14853+531441*t) (14653+524288*t) 16 :=
  levantar 14853 14653 16 10 t (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem residuos {p : Nat} (r : p%27=3) :
    (4*p+1)%3=1 ∧ (4*(4*p+1))%27=25 := by omega

#print axioms levantar
#print axioms corta
#print axioms pendiente
#print axioms residuos
end ContrasteRuta
