/- Invertir un valor afín con constante positiva a través de una racha. -/
import VueltaCuarto
namespace ConstanteCuarto
open Salidas RachaDerecha EntradaDirecta DosTrasRacha BaseSalida

theorem inversa {s U M B : Nat} (z : 0<B) (p : iterar s U=3^s*M+B) :
    ∃ L C, 0<C ∧ U=L*M+C ∧ 3^s*C≤B*L := by
  induction s generalizing U M with
  | zero => exact ⟨1,B,z,p,by simp⟩
  | succ s ih =>
    rw [abrir,Nat.pow_succ,Nat.mul_assoc] at p
    obtain ⟨L,C,u,x,w⟩ := ih p
    rw [Nat.mul_left_comm L] at x
    unfold T at x; split at x
    · refine ⟨6*L,2*C,by omega,by rw [Nat.mul_assoc]; omega,?_⟩
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (3^s),Nat.mul_left_comm B]
      omega
    have q : 3*((2*C-1)/3)≤2*C := by omega
    have b := Nat.mul_le_mul_left (3^s) q
    rw [Nat.mul_left_comm (3^s) 2] at b
    refine ⟨2*L,(2*C-1)/3,by omega,by rw [Nat.mul_assoc]; omega,?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm B]
    omega

theorem factor {s U M B : Nat} (z : 0<B) (p : iterar s U=3^s*M+B) : 3^s*M<B*U := by
  obtain ⟨L,C,u,x,w⟩ := inversa z p
  have b := Nat.mul_le_mul_left (3^s) (show 1≤C by omega)
  rw [Nat.mul_one] at b
  have v := Nat.mul_le_mul_right M (Nat.le_trans b w)
  rw [Nat.mul_assoc B] at v
  rw [x,Nat.mul_add]
  exact Nat.lt_of_le_of_lt v (Nat.lt_add_of_pos_right (Nat.mul_pos z u))

theorem adelanto {s d : Nat} (p : 2^d*3^s<2*(3^d*2^s)) : s≤d+1 := by
  apply Nat.le_of_not_lt
  intro w
  obtain ⟨r,h⟩ := Nat.exists_eq_add_of_le (show d+2≤s by omega)
  rw [h,Nat.pow_add,Nat.pow_add,Nat.pow_add,Nat.pow_add] at p
  have a : 2^d*(3^d*3^2*3^r)=9*(2^d*3^d*3^r) := by
    rw [show 3^2=9 by decide]
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  have b : 2*(3^d*(2^d*2^2*2^r))=8*(2^d*3^d*2^r) := by
    rw [show 2^2=4 by decide,show 8=2*4 by decide]
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [a,b] at p
  have := Nat.mul_le_mul_left (2^d*3^d) (Nat.pow_le_pow_left (by decide : 2≤3) r)
  omega

theorem lineal {s n k v A c B : Nat} (g : 0<k) (a : Sitio k A) (h : 81*k+21=2^s*v)
    (b : 0<B) (y : B≤2*c) (p : iterar n A=c*(3^s*v)+B) : 2*s≤n+1 := by
  let e := min n s
  let d := n-e
  have f : e≤s ∧ e≤n ∧ d+e=n := by unfold d e; omega
  have z : iterar e (iterar d A)=3^e*(3^(s-e)*(c*v))+B := by
    rw [← sumar,f.2.2,p,← Nat.mul_assoc (3^e),← Nat.pow_add,
      show e+(s-e)=s by omega,Nat.mul_left_comm (3^s)]
  have t := factor b z
  rw [← Nat.mul_assoc (3^e),← Nat.pow_add,show e+(s-e)=s by omega,
      Nat.mul_left_comm (3^s)] at t
  have m := Nat.lt_of_lt_of_le t (Nat.mul_le_mul_right _ y)
  rw [Nat.mul_comm 2 c,Nat.mul_assoc] at m
  have l := Nat.lt_of_mul_lt_mul_left m
  have u := tamano g a
  have j := Nat.mul_lt_mul_of_pos_left (show 3^s*v<2*(iterar d A+1) by omega)
    (Nat.pow_pos (by decide : 0<2) (n:=d))
  rw [Nat.mul_left_comm (2^d) 2] at j
  have r := Nat.le_trans (cota d A) (Nat.mul_le_mul_left _ (show A+1≤2^s*v by omega))
  have w := Nat.lt_of_lt_of_le j (Nat.mul_le_mul_left 2 r)
  rw [← Nat.mul_assoc,← Nat.mul_assoc (3^d),← Nat.mul_assoc 2] at w
  have := adelanto (Nat.lt_of_mul_lt_mul_right w)
  unfold d e at this
  by_cases hn : n=0
  · subst n
    change A=c*(3^s*v)+B at p
    have := Nat.le_mul_of_pos_left (3^s*v) (show 0<c by omega)
    have := Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by decide : 2≤3) s)
    omega
  omega

#print axioms inversa
#print axioms factor
#print axioms adelanto
#print axioms lineal
end ConstanteCuarto
