/- Transporte de un color en un intervalo (l,l+n] y sus duplicaciones.
   El color puede distinguir una sola clase. No se presupone cuál predomina. -/
import PuenteLazo
namespace ColaLazos

def cuenta (f : Nat → Nat) (l : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => cuenta f l n + f (l+n+1)

def punto (C : Nat → Bool) (b : Nat) := (C b).toNat
def cambia (C : Nat → Bool) (b : Nat) :=
  if C b == C ((b+1)/2) then 0 else 1

theorem hija (C : Nat → Bool) (a b : Nat) (e : (b+1)/2=a) :
    punto C a ≤ punto C b + cambia C b := by
  unfold punto cambia
  rw [e]
  cases C a <;> cases C b <;> decide

theorem paso (C : Nat → Bool) (l n : Nat) :
    2*cuenta (punto C) l n ≤ cuenta (punto C) (2*l) (2*n) +
      cuenta (cambia C) (2*l) (2*n) := by
  induction n with
  | zero => simp [cuenta]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    simp only [cuenta]
    have a := hija C (l+n+1) (2*l+2*n+1) (by omega)
    have b := hija C (l+n+1) (2*l+(2*n+1)+1) (by omega)
    omega

def perdida (C : Nat → Bool) (l n : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => 2*perdida C l n d + cuenta (cambia C) (2^(d+1)*l) (2^(d+1)*n)

theorem finita (C : Nat → Bool) (l n d : Nat) :
    2^d*cuenta (punto C) l n ≤ cuenta (punto C) (2^d*l) (2^d*n) +
      perdida C l n d := by
  induction d with
  | zero => simp [perdida]
  | succ d ih =>
    rw [perdida,Nat.pow_succ']
    simp only [Nat.mul_assoc 2]
    have := paso C (2^d*l) (2^d*n)
    omega

theorem cargo {N b a p : Nat} (n : N>0) (h : 2*(36*N-1)<b)
    (u : b≤16*a) (v : a≤6144*b) (l : 3*a≤p) (t : p≤1157*a) :
    13*N≤p ∧ p≤7108608*b := by omega

theorem margen {c W : Nat} (k : c≤8387342) (h : 16777216*c+62151264≤W) :
    50000000*(16777216*c)<(50000000-21)*W := by omega

theorem exponencial : 4*(120*5^5) <
    120*5^5 + 120*7*5^4 + 60*7^2*5^3 + 20*7^3*5^2 + 5*7^4*5 + 7^5 := by decide

/- Basta una recurrencia con crecimiento 23 y término adicional de base 22.
   Otra elección es 13 con término adicional de base 12. -/
theorem bloques {U : Nat → Nat} {C r : Nat}
    (h : ∀ n, U (n+1) ≤ (r+1)*U n+C*r^n) (n : Nat) :
    U n+C*r^n ≤ (U 0+C)*(r+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have p := Nat.mul_le_mul_right (r+1) ih
    rw [Nat.add_mul,Nat.mul_comm (U n),Nat.mul_succ (C*r^n)] at p
    rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc]
    have := h n
    omega

theorem bases : 23^100 < 32^91 ∧ 13^4 < 32^3 ∧ 384 < 32^2 := by decide +kernel

#print axioms bloques
#print axioms bases
#print axioms finita
#print axioms cargo
#print axioms margen
#print axioms exponencial
end ColaLazos
