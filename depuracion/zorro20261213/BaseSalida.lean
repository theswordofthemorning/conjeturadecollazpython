/- Cuánto tiempo necesita un visitante antes de los dos pasos forzados. -/
import PredecesorSalida
import MoldeFino
namespace BaseSalida
open Salidas RachaDerecha EntradaDirecta DosTrasRacha PredecesorSalida MoldeFino

theorem tamano {k A : Nat} (g : 0<k) (a : Sitio k A) : A+1<81*k := by
  rcases a with ⟨l,r,p⟩|⟨l,r,p⟩ <;> omega

theorem piso {w m A B : Nat} (p : Fino w m) (h : A+m=3^w*B) (b : 0<B) :
    3^w*(B-1)≤A := by
  have := producto p
  rw [show B=B-1+1 by omega,Nat.mul_add,Nat.mul_one] at h
  omega

theorem tiempo {A n i v : Nat} (h : A+1<2*(2^i*v)) (q : A%9=2) (t : v%3=0)
    (p : iterar n A+1=3^i*v) : i≤n := by
  apply Nat.le_of_not_lt
  intro u
  by_cases b : i=n+1
  · subst i
    rw [Nat.pow_succ,Nat.mul_assoc] at p h
    obtain ⟨w,m,f,e⟩ := MoldeFino.patron p
    rw [Nat.mul_left_comm (2^n)] at e h
    cases w with
    | zero =>
      have r : m=1 := by have := f.2.1; have := f.1; omega
      have l : 2^n*v%3=0 := by rw [Nat.mul_mod,t]; simp
      simp only [Nat.pow_zero,Nat.one_mul] at e
      omega
    | succ w =>
      have r := piso f e (by omega)
      have s := Nat.mul_le_mul_right (3*(2^n*v)-1)
        (Nat.pow_le_pow_right (by decide : 0<3) (show 1≤w+1 by omega))
      omega
  obtain ⟨r,z⟩ := Nat.exists_eq_add_of_le (show n+2≤i by omega)
  subst i
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_left_comm (2^n) 4] at h
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_left_comm (3^n) 9] at p
  have c := cota n A
  rw [p,Nat.mul_left_comm (2^n) 9,Nat.mul_left_comm (2^n) (3^n),
    Nat.mul_left_comm 9] at c
  have := Nat.le_of_mul_le_mul_left c (Nat.pow_pos (by decide))
  have := Nat.mul_le_mul_left (2^n) (Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by decide : 2≤3) r))
  omega

theorem tope {k A B w m d : Nat} (g : 0<k) (a : Sitio k A) (b : 81*k≤2*(B-1))
    (p : Fino w m) (h : iterar d A+m=3^w*B) : 2^d*3^w<2*3^d := by
  have l := tamano g a
  have e := Nat.mul_le_mul_left (2^d) (piso p h (by omega))
  have x := Nat.mul_le_mul_left (2^d*3^w) b
  rw [← Nat.mul_assoc] at e
  rw [Nat.mul_left_comm _ 2] at x
  have u := cota d A
  rw [Nat.mul_add,Nat.mul_one] at u
  have t := Nat.mul_le_mul_left (3^d) (show A+1≤81*k by omega)
  apply Nat.lt_of_mul_lt_mul_right (a:=81*k)
  rw [Nat.mul_assoc 2]
  have : 0<2^d := Nat.pow_pos (by decide)
  omega

theorem ocho {d w : Nat} (p : 2^d*3^w<2*3^d) (a : d≤22) : w≤8 := by
  have r : ∀ i ∈ List.range 23, 2*3^i≤2^i*3^9 := by decide +kernel
  apply Nat.le_of_not_lt
  intro h
  have := r d (List.mem_range.mpr (by omega))
  have := Nat.mul_le_mul_left (2^d) (Nat.pow_le_pow_right (by decide : 0<3)
    (show 9≤w by omega))
  omega

theorem origen {k A n i v B : Nat} (g : 0<k) (a : Sitio k A) (b : 81*k≤2*(B-1))
    (z : B=2^i*v) (t : v%3=0) (p : iterar n A+1=3^i*v) :
    ∃ d w m, n=d+i ∧ Fino w m ∧ iterar d A+m=3^w*B ∧ 2^d*3^w<2*3^d := by
  have := tamano g a
  have l := tiempo (by omega : A+1<2*(2^i*v)) (sitio a).1 t p
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le l
  rw [e,Nat.add_comm i d,sumar] at p
  obtain ⟨w,m,f,h⟩ := MoldeFino.patron p
  rw [← z] at h
  exact ⟨d,w,m,by omega,f,h,tope g a b f h⟩

#print axioms tiempo
#print axioms origen
#print axioms ocho
end BaseSalida
