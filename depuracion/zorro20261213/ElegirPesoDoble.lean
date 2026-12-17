/- Elección del peso de ascenso y verificación del regreso
   directamente sobre X y el entero M. -/
import OctavaDoble
namespace ElegirPesoDoble
open PresupuestoDoble OctavaDoble PesoUmbral
variable {X M h i r k l : Nat}

theorem elegir (i : Nat) (u : 0<X) (g : X≤M) :
    ∃ r, 8*2^i*M≤3^(r+1)*X ∧ 3^r*X<8*2^i*M := by
  let v := 8*2^i*M
  have a : v≤3^v*X := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.le_trans (Nat.pow_le_pow_left (by decide : 2≤3) _)
      (Nat.le_mul_of_pos_right _ u))
  obtain ⟨j,t,b⟩ := primero (P:=fun j => v≤3^j*X) a
  cases j with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at t
    have d : 8*M≤v := by
      unfold v
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    omega
  | succ j => exact ⟨j,t,Nat.lt_of_not_ge (b j (by omega))⟩

theorem suelo (g : X<2^(h+1)) (v : 2^(28*h/25)≤M)
    (u : 8*2^i*M≤3^r*X) : 630928*(100*i+100+12*h)≤100000000*r := by
  have b : 2^(i+2+28*h/25-h)≤3^r := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=h+1) (by decide : 0<2))
    calc
      _ = 8*2^i*2^(28*h/25) := by
        rw [← Nat.pow_add,show i+2+28*h/25-h+(h+1)=3+i+28*h/25 by omega,
          Nat.pow_add,Nat.pow_add 2 3]
      _ ≤ 8*2^i*M := Nat.mul_le_mul_left _ v
      _ ≤ 3^r*X := u
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_lt g)
  have := dos_tres b
  omega

theorem cima (d : 0<X) (g : X<2^(h+1)) (p : M^25≤X^28) (u : 3^r*X<8*2^i*M) :
    105400*(r+1)≤665*(100*i+312+12*h)+105400 := by
  have b : 3^(r*25)≤2^((3+i)*25+(h+1)*3) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=25) d)
    calc
      _ = (3^r*X)^25 := by rw [Nat.mul_pow,Nat.pow_mul]
      _ ≤ (8*2^i*M)^25 := Nat.pow_le_pow_left (Nat.le_of_lt u) _
      _ = 2^((3+i)*25)*M^25 := by
        rw [Nat.mul_pow,Nat.pow_mul 2,Nat.pow_add]
      _ ≤ 2^((3+i)*25)*X^28 := Nat.mul_le_mul_left _ p
      _ = 2^((3+i)*25)*X^3*X^25 := by
        rw [Nat.mul_assoc,← Nat.pow_add]
      _ ≤ 2^((3+i)*25)*(2^(h+1))^3*X^25 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt g) _))
      _ = _ := by rw [← Nat.pow_mul,Nat.pow_add 2 ((3+i)*25)]
  have := tres_dos b
  omega

theorem vuelve (g : 4194304≤h) (f : i=39*h/100) (e : i+3+k=h)
    (u : l=(80441*k+199999)/200000) (t : 9*(M+1)≤2*2^(ancho h)) :
    3^l*(64*M)≤2^k*2^(nivel h) := by
  let m := k+nivel h-(6+ancho h)
  have p : 1539*l≤m*971 := by unfold m nivel ancho; omega
  have a : 3^l≤2^m := comparar (by decide : 0<971)
    (Nat.le_of_lt MargenesCaida.pendiente.1) (by decide) p
  refine Nat.le_trans (Nat.mul_le_mul a (Nat.mul_le_mul_left _ (by omega : M≤2^(ancho h)))) ?_
  rw [show 64=2^6 by decide,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold m nivel ancho; omega)

end ElegirPesoDoble
#print axioms ElegirPesoDoble.elegir
#print axioms ElegirPesoDoble.suelo
#print axioms ElegirPesoDoble.cima
#print axioms ElegirPesoDoble.vuelve
