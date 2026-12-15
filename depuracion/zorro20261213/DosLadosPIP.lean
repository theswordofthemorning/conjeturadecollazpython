/- Qué niveles están disponibles para cada origen de tipo I.
   El nivel s es el centro. Por debajo de s siempre hay visita. -/
import NivelDerecho
import SalidaSinDerecha
namespace RamaImpar.PIP
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 5700000
set_option maxRecDepth 15000
attribute [local irreducible] iterar peso T

theorem cualesD {b k t a d : Nat} (f : ladoSolo (b,k)=true) (c : niveles (b,k)=true)
    (r : 2^a∣iterar 20 (b+9*2^20*t)+1) (l : d≤8) :
    D (b+9*2^20*t) (20+a) d ↔ 0<d ∧ d=(invitado b).1 := by
  simp only [niveles,Bool.and_eq_true,decide_eq_true_eq] at c
  by_cases z : d=0
  · subst d
    have u := (excluyeDos f r).1
    simpa [D,derecho] using u
  by_cases e : d=1
  · subst d
    have u := (excluyeDos f r).2
    unfold D derecho
    rw [show 3^1*(iterar (20+a) (b+9*2^20*t)+1)-1=3*iterar (20+a) (b+9*2^20*t)+2 by omega]
    exact iff_of_false u (by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤d by omega)
  rw [Nat.add_comm 2 i] at *
  have j := List.all_eq_true.mp c.2 i (List.mem_range.mpr (by omega))
  simp only [ladoSolo,Bool.and_eq_true,decide_eq_true_eq] at f
  obtain ⟨⟨⟨_,_,_,_,w,g,_⟩,_⟩,_⟩ := f
  simp only [compruebaNivel] at j
  split at j
  next eq =>
    have v : D b 20 (i+2) := by
      unfold D
      rw [w]
      simp only [decide_eq_true_eq] at j
      exact ⟨_,(invitado b).2.2,j⟩
    exact iff_of_true (prolongaD (Nat.zero_le a) r (subeD v t)) (by omega)
  next eq =>
    have v : ¬D (b+9*2^20*t) (20+a) (i+2) := by
      apply fueraD (by rw [w]; decide) g _ r
      intro y u
      unfold D at u
      rw [(alzarNueve _ _ _).2,escala] at u
      have a1 : peso (20+18) (b+9*2^20*k)=31 := by
        rw [sumaPesos,pesoUnos g,(alzarNueve _ _ _).2,w]
      rw [a1] at u
      obtain ⟨m,h,_,_,a2⟩ := u
      exact (leer j a2).1 rfl
    exact iff_of_false v (by omega)

theorem izquierda {n a L q : Nat} (r : iterar 20 n+1=2^a*q)
    (c : iterar 20 n%3=2) (b : 9*(iterar 20 n+1)≤16*n) (l : L<a) :
    Listo n (20+a) (15+L) (3^L*q-1) := by
  have q3 : 3∣q := by
    have v : 3∣2^a*q := by rw [←r]; omega
    exact ((show Nat.Coprime 3 2 by decide).pow_right a).dvd_of_dvd_mul_left v
  obtain ⟨z,rfl⟩ := q3
  have e : iterar 20 n+1=3*(2^a*z) := by rw [r,Nat.mul_left_comm]
  have z1 : 0<z := Nat.pos_of_mul_pos_left (show 0<2^a*z by omega)
  have v := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (n:=2) (by decide)
      (show L+1≤a by omega))
  have u := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (n:=2) (by decide)
      (show 1≤L+1 by omega))
  let m := 2^(L+1)*z-1
  have x : m+1=2^(L+1)*z := by unfold m; omega
  have y := unos x
  have w := pesoUnos (show 2^(L+1)∣m+1 from ⟨_,x⟩)
  refine ⟨m,L+1,by omega,by omega,?_,by omega,?_⟩
  · rw [Nat.pow_succ,Nat.mul_assoc] at y
    omega
  · rw [w,show 15+L-(L+1)=14 by omega,Nat.pow_add 2 20]
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show L+1≤a by omega)
    omega

#print axioms cualesD
#print axioms izquierda
end RamaImpar.PIP
