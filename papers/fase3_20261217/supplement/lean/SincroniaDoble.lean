/- Dos lados sin apoyo sólo pueden encontrarse con relojes iguales
   hasta 400, dentro de sus prefijos ordinarios. -/
import SeparacionDoble
namespace SincroniaDoble
open Salidas TresUnos EntradaDirecta HuellaPrefijo InduccionVecinas SeparacionDoble

theorem cuantos (a j : Nat) : peso j a≤j := by
  induction j with
  | zero => simp [peso]
  | succ j ih =>
    rw [sumarPeso j 1,show peso 1 (iterar j a)=iterar j a%2 by simp [peso]]
    omega

theorem suelo {k H a : Nat} (g : 1048576≤k) (b : RaicesGrafo.Lado k a)
    (n : ¬Apoyada k H a) {i : Nat} (l : i≤H) : 1000000≤iterar i a := by
  have z : ¬2*(iterar i a+1)≤9*k+2 := fun z => n (corte b l z)
  omega

theorem margen {i j a b u v : Nat} (g : 0<a) (t : i≤400)
    (w : ∀ n, n≤i → 1000000≤iterar n a)
    (z : iterar i a=iterar j b) (h : v*a≤u*(b+1)) :
    2999000*(2^i*(3^(peso j b)*v))≤3000000*(2^j*(3^(peso i a)*u)) := by
  have c := SeparacionDoble.cota w
  have l := w i (Nat.le_refl i)
  have r := cuantos a i
  have d : 2999000*(iterar i a+1)≤(3000000-peso i a)*iterar i a := by
    have := Nat.mul_le_mul_right (iterar i a) (show 2999600≤3000000-peso i a by omega)
    omega
  have e := techo j b
  rw [← z] at e
  apply Nat.le_of_mul_le_mul_right _ g
  calc
    _ = (2999000*2^i*3^(peso j b))*(v*a) := by simp only [Nat.mul_assoc]
    _ ≤ (2999000*2^i*3^(peso j b))*(u*(b+1)) := Nat.mul_le_mul_left _ h
    _ = (2999000*2^i*u)*(3^(peso j b)*(b+1)) := by
        simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    _ ≤ (2999000*2^i*u)*(2^j*(iterar i a+1)) := Nat.mul_le_mul_left _ e
    _ = u*2^j*(2^i*(2999000*(iterar i a+1))) := by
        simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    _ ≤ u*2^j*(3000000*(3^(peso i a)*a)) := Nat.mul_le_mul_left _
        (Nat.le_trans (Nat.mul_le_mul_left _ d) c)
    _ = _ := by simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem sincronia {k H i j : Nat} (g : 1048576≤k) (n : Doble k H)
    (li : i≤H) (lj : j≤H) (ui : i≤400) (uj : j≤400)
    (e : iterar i (9*k+2)=iterar j (81*k+20)) :
    i=j ∧ peso i (9*k+2)=peso j (81*k+20)+2 := by
  have a := margen (u:=1) (v:=9) (by omega) ui
    (fun _ p => suelo g (Or.inl rfl) n.1 (Nat.le_trans p li)) e (by omega)
  have b := margen (u:=9) (v:=1) (by omega) uj
    (fun _ p => suelo g (Or.inr rfl) n.2 (Nat.le_trans p lj)) e.symm (by omega)
  simp only [Nat.mul_one] at a b
  have l := cuantos (9*k+2) i
  have r := cuantos (81*k+20) j
  have p : Cerca (2^i*3^(peso j (81*k+20)+2)) (2^j*3^peso i (9*k+2)) := by
    rw [Nat.pow_add]
    exact ⟨a,b⟩
  obtain ⟨h,t⟩ := separar (by omega) (by omega) p
  exact ⟨h,t.symm⟩

theorem levantar {k H i : Nat} (g : 1048576≤k) (n : Doble k H)
    (l : i≤H) (u : i≤400) (e : iterar i (9*k+2)=iterar i (81*k+20)) (b : Nat) :
    iterar i (9*(k+2^i*b)+2)=iterar i (81*(k+2^i*b)+20) := by
  have z := (sincronia g n l l u u e).2
  rw [show 9*(k+2^i*b)+2=9*k+2+2^i*(9*b) by rw [Nat.mul_left_comm (2^i)]; omega,
      show 81*(k+2^i*b)+20=81*k+20+2^i*(81*b) by rw [Nat.mul_left_comm (2^i)]; omega,
      trasladar,trasladar,e,z,Nat.pow_add,Nat.mul_assoc]
  rw [show 3^2*(9*b)=81*b by omega]

#print axioms levantar
#print axioms margen
#print axioms sincronia
end SincroniaDoble
