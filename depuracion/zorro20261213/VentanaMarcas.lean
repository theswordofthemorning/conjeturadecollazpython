/- El último paso del primer cruce es impar. Basta un período
   controlado por la ganancia en el cruce y por su fecha. -/
import CruceTernario
namespace VentanaMarcas
open TiempoTecho ConteoTernario
variable {N a b r j w X : Nat} {f : Nat → Nat}

theorem salto {e : Nat} (h : e≤1) (p : b*3^r≤a*2^j)
    (q : a*2^(j+1)<b*3^(r+e)) : e=1 ∧ 2*(b*3^(r+e))≤3*(a*2^(j+1)) := by
  rw [Nat.pow_succ,← Nat.mul_assoc] at q
  have u : e=1 := by
    by_cases g : e=1
    · exact g
    rw [show e=0 by omega,Nat.add_zero] at q
    omega
  rw [u,Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc b,← Nat.mul_assoc a]
  omega

theorem modulo (p : 2*(X*3^r)≤3*(a*2^j)) (h : 2^(j+w)≤X) :
    2*2^w*3^(r+3)≤81*a := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=j) (by decide : 0<2))
  calc
    _ = 27*(2*(2^(j+w)*3^r)) := by
      rw [Nat.pow_add,Nat.pow_add,show (3:Nat)^3=27 by decide,show 2*2^w* (3^r*27) =
        27*(2*2^w*3^r) by ac_rfl]
      ac_rfl
    _ ≤ 27*(2*(X*3^r)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))
    _ ≤ 27*(3*(a*2^j)) := Nat.mul_le_mul_left _ p
    _ = 2^j*(81*a) := by rw [show 81=27*3 by decide]; ac_rfl

theorem repeticion (p : Periodica f N) (k m : Nat) :
    suma (fun i => f (k+i)) (m*N)=m*suma f N := by
  induction m with
  | zero => simp [suma]
  | succ m ih =>
    rw [Nat.succ_mul,Nat.succ_mul,CapasPrefijos.partir,ih]
    simp only [← Nat.add_assoc,girar p]

theorem intervalo (p : Periodica f N) (g : 0<N) (k l : Nat) :
    let S := suma (fun i => f (k+i)) l
    let R := suma f N
    l*R≤N*(S+R) ∧ N*S≤(l+N)*R := by
  let m := l/N
  have r : m*N≤l := Nat.div_mul_le_self _ _
  have q : l≤(m+1)*N := by
    rw [Nat.succ_mul]
    have a := Nat.mod_add_div l N
    rw [Nat.mul_comm N] at a
    have b := Nat.mod_lt l g
    unfold m
    omega
  have c (i j : Nat) (t : i≤j) :
      suma (fun u => f (k+u)) i≤suma (fun u => f (k+u)) j := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le t
    rw [CapasPrefijos.partir]
    omega
  have a := c _ _ r
  have b := c _ _ q
  rw [repeticion p] at a b
  dsimp only
  constructor
  · calc
      _ ≤ ((m+1)*N)*suma f N := Nat.mul_le_mul_right _ q
      _ = N*(m*suma f N+suma f N) := by rw [← Nat.succ_mul,Nat.succ_eq_add_one]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right a _)
  · calc
      _ ≤ N*((m+1)*suma f N) := Nat.mul_le_mul_left _ b
      _ = (m*N+N)*suma f N := by rw [← Nat.succ_mul,Nat.succ_eq_add_one]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_right r _)

end VentanaMarcas
#print axioms VentanaMarcas.salto
#print axioms VentanaMarcas.modulo
#print axioms VentanaMarcas.repeticion
#print axioms VentanaMarcas.intervalo
