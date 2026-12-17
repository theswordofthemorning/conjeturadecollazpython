import CuatroPares
namespace ConstanteDos
open Salidas RachaDerecha EntradaDirecta DosTrasRacha BaseSalida CuatroPares

theorem inversa {s U M : Nat} (p : iterar s U=3^s*M+2) :
    ∃ L C, 0<C ∧ U=L*M+C ∧ 3^s*C≤2*L := by
  induction s generalizing U M with
  | zero => exact ⟨1,2,by decide,p,by decide⟩
  | succ s ih =>
    rw [abrir,Nat.pow_succ,Nat.mul_assoc] at p
    obtain ⟨L,C,u,x,z⟩ := ih p
    rw [Nat.mul_left_comm L] at x
    unfold T at x; split at x
    · refine ⟨6*L,2*C,by omega,by rw [Nat.mul_assoc]; omega,?_⟩
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (3^s)]
      omega
    have q : 3*((2*C-1)/3)≤2*C := by omega
    have b := Nat.mul_le_mul_left (3^s) q
    rw [Nat.mul_left_comm (3^s) 2] at b
    refine ⟨2*L,(2*C-1)/3,by omega,by rw [Nat.mul_assoc]; omega,?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc]
    omega

theorem mitad {s U M : Nat} (p : iterar s U=3^s*M+2) : 3^s*M<2*U := by
  obtain ⟨L,C,u,x,z⟩ := inversa p
  have b := Nat.mul_le_mul_left (3^s) (show 1≤C by omega)
  rw [Nat.mul_one] at b
  have v := Nat.mul_le_mul_right M (Nat.le_trans b z)
  rw [Nat.mul_assoc 2] at v
  omega

theorem dividir {s n k A v q : Nat} (g : 0<k) (a : Sitio k A) (h : 81*k+21=2^s*v)
    (l : 0<q) (p : iterar n A=6*(q*(3^s*v))+2) :
    ∃ d, n=d+s ∧ 2^d*3^s*3<3^d*2^s := by
  have u := tamano g a
  have p1 : iterar n A=3^s*(6*(q*v))+2 := by
    rw [Nat.mul_left_comm (3^s) 6,Nat.mul_left_comm (3^s) q]; exact p
  have mn : s≤n := by
    apply Nat.le_of_not_lt
    intro r
    obtain ⟨z,e⟩ := Nat.exists_eq_add_of_le (show n≤s by omega)
    rw [e,Nat.pow_add,Nat.mul_assoc] at p1
    have b := mitad p1
    rw [← Nat.mul_assoc,← Nat.pow_add,← e] at b
    have y := Nat.mul_le_mul_left (3^s) (Nat.mul_le_mul_left 6
      (Nat.le_mul_of_pos_left v l))
    rw [Nat.mul_left_comm (3^s) 6] at y
    have := Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by decide : 2≤3) s)
    omega
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le mn
  rw [Nat.add_comm s d] at e
  rw [e,sumar] at p1
  have b := mitad p1
  have y := Nat.mul_le_mul_left (3^s) (Nat.mul_le_mul_left 6
    (Nat.le_mul_of_pos_left v l))
  rw [Nat.mul_left_comm (3^s) 6] at y
  have c := Nat.mul_lt_mul_of_pos_left
    (show 3^s*3*v < iterar d A+1 by rw [Nat.mul_right_comm]; omega)
    (Nat.pow_pos (by decide : 0<2) (n:=d))
  have z := Nat.lt_trans (Nat.lt_of_lt_of_le c (cota d A))
    (Nat.mul_lt_mul_of_pos_left (show A+1<2^s*v by omega) (Nat.pow_pos (by decide)))
  rw [← Nat.mul_assoc,← Nat.mul_assoc (3^d),← Nat.mul_assoc (2^d)] at z
  exact ⟨d,e,Nat.lt_of_mul_lt_mul_right z⟩

theorem lineal {s d : Nat} (h : 2^d*3^s*3<3^d*2^s) : s+3≤d := by
  apply Nat.le_of_not_lt
  intro b
  obtain ⟨r,p⟩ := Nat.exists_eq_add_of_le (show d≤s+2 by omega)
  have f := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide : 0<2) (n:=r)))
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) r))
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc (3^r),
    ← Nat.pow_add,← Nat.pow_add,Nat.add_comm r d,← p,Nat.pow_add,Nat.pow_add,
    Nat.mul_right_comm (2^s),Nat.mul_right_comm (3^s),Nat.mul_comm (3^s) (2^s)] at f
  omega

#print axioms mitad
#print axioms dividir
#print axioms lineal
end ConstanteDos
