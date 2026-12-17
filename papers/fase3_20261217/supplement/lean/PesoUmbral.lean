/- Referencia entera para las barreras que aparecen en
   los dos descartes. Se usa una pendiente racional por debajo. -/
import BinomialesCaida
namespace PesoUmbral
set_option exponentiation.threshold 200000
set_option maxHeartbeats 1200000
variable {n m a b s t : Nat}

def piso (n : Nat) := 78866*n/125000
def cota (n : Nat) := (118745*n+124999)/125000+1
def base (n : Nat) := 12^(piso n)*7^(n-piso n)

theorem raiz (g : 0<s) (p : a^s≤b^s) : a≤b :=
  Nat.le_of_not_lt (fun e => Nat.not_le.mpr (Nat.pow_lt_pow_left e (Nat.ne_of_gt g)) p)

theorem comparar (g : 0<s) (p : a^s≤b^t) (d : 0<b) (r : t*n≤m*s) :
    a^n≤b^m := by
  apply raiz g
  rw [← Nat.pow_mul,Nat.mul_comm n,Nat.pow_mul,← Nat.pow_mul b]
  have v := Nat.pow_le_pow_left p n
  rw [← Nat.pow_mul b] at v
  exact Nat.le_trans v (Nat.pow_le_pow_right d r)

theorem ternaria (n : Nat) : 3^(piso n)≤2^n :=
  comparar (by decide : 0<971) (Nat.le_of_lt MargenesCaida.pendiente.1) (by decide)
    (by unfold piso; omega)

theorem positivo (n : Nat) : 0<base n :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

theorem fijo : 19^125000≤2^118745*(12^78866*7^46134) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=78866) (by decide : 0<7))
  refine Nat.le_trans (Nat.le_of_lt MargenesCaida.costo) (Nat.le_of_eq ?_)
  rw [show 125000=46134+78866 by decide,Nat.pow_add 7]

theorem ajustar (n : Nat) :
    (12^78866*7^46134)^n*7^125000 ≤ (12*base n)^125000 := by
  unfold base
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_assoc,← Nat.pow_add,
    ← Nat.mul_assoc 12,← Nat.pow_succ',Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul]
  refine EntropiaEntera.repartir (by decide) ?_ ?_ <;> unfold piso <;> omega

theorem diecinueve (n : Nat) : 19^n≤2^(cota n)*base n := by
  let u := (118745*n+124999)/125000
  have y := Nat.pow_le_pow_left fijo n
  rw [Nat.mul_pow,← Nat.pow_mul 2] at y
  have h := Nat.le_trans y (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0<2) (by unfold u; omega : 118745*n≤u*125000)))
  rw [Nat.pow_mul 2,← Nat.pow_mul 19,Nat.mul_comm 125000 n,Nat.pow_mul 19] at h
  have p : 19^n*7≤2^u*(12*base n) := by
    apply raiz (by decide : 0<125000)
    rw [Nat.mul_pow,Nat.mul_pow (2^u)]
    refine Nat.le_trans (Nat.mul_le_mul_right _ h) ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (ajustar n)
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0<7)
  change 19^n*7≤2^(u+1)*base n*7
  rw [Nat.pow_succ]
  rw [Nat.mul_left_comm (2^u) 12] at p
  rw [Nat.mul_right_comm (2^u) 2]
  omega

end PesoUmbral
#print axioms PesoUmbral.comparar
#print axioms PesoUmbral.ternaria
#print axioms PesoUmbral.fijo
#print axioms PesoUmbral.ajustar
#print axioms PesoUmbral.diecinueve
