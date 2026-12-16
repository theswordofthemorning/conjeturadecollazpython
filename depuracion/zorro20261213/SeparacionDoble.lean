/- Una cota inferior de la pendiente a partir de un suelo uniforme. -/
import PuertosHuella
namespace SeparacionDoble
open Salidas TresUnos EntradaDirecta

theorem impar {p z : Nat} (h : 1000000≤z) :
    (3000000-(p+1))*(3*z+1) ≤ 3*((3000000-p)*z) := by
  by_cases b : p≥3000000
  · rw [show 3000000-(p+1)=0 by omega]; omega
  rw [show 3000000-p=(3000000-(p+1))+1 by omega,Nat.add_mul,Nat.one_mul,Nat.mul_add,
      Nat.mul_one,Nat.mul_left_comm _ 3 z]
  omega

theorem cota {a j : Nat} (e : ∀ i, i≤j → 1000000≤iterar i a) :
    2^j*((3000000-peso j a)*iterar j a) ≤ 3000000*(3^(peso j a)*a) := by
  induction j with
  | zero => simp [peso,iterar]
  | succ j ih =>
    have t := ih (fun i l => e i (by omega))
    have u := e j (by omega)
    rw [sumarPeso j 1,sumar j 1,Nat.pow_succ',Nat.mul_assoc 2,Nat.mul_left_comm 2]
    generalize peso j a = p at *
    generalize iterar j a = z at *
    have v : peso 1 z=z%2 := by simp [peso]
    rw [v,show iterar 1 z=T z by rfl]
    by_cases o : z%2=0
    · rw [o,Nat.add_zero,Nat.mul_left_comm 2,show 2*T z=z by unfold T; split <;> omega]
      exact t
    rw [show z%2=1 by omega,Nat.mul_left_comm 2,show 2*T z=3*z+1 by unfold T; split <;> omega,
      Nat.pow_succ',Nat.mul_assoc 3,Nat.mul_left_comm 3000000]
    have w := Nat.mul_le_mul_left (2^j) (impar (p:=p) u)
    rw [Nat.mul_left_comm (2^j) 3] at w
    omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
theorem hueco : ∀ r ∈ List.range 403, 0<r →
    3000000*3^r < 2999000*2^((3^r).log2+1) ∧
    3000000*2^((3^r).log2) < 2999000*3^r := by decide +kernel

def Cerca (a b : Nat) := 2999000*a≤3000000*b ∧ 2999000*b≤3000000*a

theorem diferente {r j : Nat} (u : r≤402) (a : Cerca (2^j) (3^r)) :
    r=0 ∧ j=0 := by
  unfold Cerca at a
  by_cases z : r=0
  · subst r
    cases j with
    | zero => exact ⟨rfl,rfl⟩
    | succ j =>
      have := Nat.pow_pos (n:=j) (show 0<2 by decide)
      rw [Nat.pow_succ'] at a
      omega
  obtain ⟨p,t⟩ := hueco r (List.mem_range.mpr (by omega)) (by omega)
  by_cases b : j≤(3^r).log2
  · have := Nat.pow_le_pow_right (by decide : 0<2) b
    omega
  have := Nat.pow_le_pow_right (by decide : 0<2) (show (3^r).log2+1≤j by omega)
  omega

theorem invertir {a b : Nat} (h : Cerca a b) : Cerca b a := ⟨h.2,h.1⟩

theorem cancelar {a b g : Nat} (h : Cerca (a*g) (b*g)) (w : 0<g) : Cerca a b := by
  unfold Cerca at *
  simp only [← Nat.mul_assoc] at h
  exact ⟨Nat.le_of_mul_le_mul_right h.1 w,Nat.le_of_mul_le_mul_right h.2 w⟩

theorem minimo {i j p r : Nat} (x : i≤j) (u : p≤402)
    (h : Cerca (2^i*3^p) (2^j*3^r)) : i=j ∧ p=r := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le x
  rw [Nat.pow_add,Nat.mul_assoc,Nat.mul_comm (2^i),Nat.mul_comm (2^i)] at h
  have a := cancelar h (Nat.pow_pos (by decide))
  by_cases y : r≤p
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le y
    rw [Nat.pow_add,Nat.mul_comm (3^r)] at a
    have := diferente (by omega : s≤402) (invertir (cancelar a (Nat.pow_pos (by decide))))
    omega
  have g := Nat.pow_le_pow_right (by decide : 0<3) (show p+1≤r by omega)
  rw [Nat.pow_succ'] at g
  have l := Nat.le_mul_of_pos_left (3^r) (Nat.pow_pos (by decide : 0<2) (n:=t))
  have := Nat.pow_pos (n:=p) (show 0<3 by decide)
  unfold Cerca at a
  omega

theorem separar {i j p r : Nat} (u : p≤402) (v : r≤402)
    (h : Cerca (2^i*3^p) (2^j*3^r)) : i=j ∧ p=r := by
  rcases Nat.le_total i j with b|b
  · exact minimo b u h
  obtain ⟨a,c⟩ := minimo b v (invertir h)
  exact ⟨a.symm,c.symm⟩

#print axioms cota
#print axioms hueco
#print axioms separar
end SeparacionDoble
