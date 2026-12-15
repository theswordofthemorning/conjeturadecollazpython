/- Un código común fija la terna al final de la ventana.
   La cota de coste afecta sólo al certificado de las ventanas registradas. -/
import UnaLongitud
namespace Franjas.Una.Terminal
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 12000

theorem mismaTerna {n H i u j k l : Nat} (hn : 500 ≤ n)
    (marco : Llega n n (n+1) 0 0 H) (marca : Punto81 n u) (hu : u ≤ H)
    (hi : i ≤ u) (hj : 21 ≤ j) (hk : 21 ≤ k) (aj : j+l ≤ i) (ak : k+l ≤ i)
    (inicial : filaEn81 n j = filaEn81 n k)
    (palabra : Coincide l (iterar j (n%2^i)) (iterar k (n%2^i))) :
    filaEn81 n (j+l) = filaEn81 n (k+l) := by
  induction l generalizing j k with
  | zero => exact inicial
  | succ l ih =>
    obtain ⟨bit,resto⟩ := palabra
    have pj := (pasar81 (j:=j) hn marco marca hu hj (by omega)).2
    have pk := (pasar81 (j:=k) hn marco marca hu hk (by omega)).2
    rw [mismoBit (i:=i) (by omega : j<i),inicial,bit] at pj
    rw [mismoBit (i:=i) (by omega : k<i)] at pk
    rw [show j+l.succ=j+1+l by omega,show k+l.succ=k+1+l by omega]
    apply ih (by omega) (by omega) (by omega) (by omega) (pj.trans pk.symm)
    rw [(ultimo j _).1,(ultimo k _).1]
    exact resto

-- La distancia máxima posible entre m+1 puntos de un intervalo de 2^d
-- enteros es estrictamente menor que 2^d, incluso al alcanzar el umbral.
theorem noCaben {d m g : Nat} {p : Nat → Nat}
    (dist : ∀ b, p b + g ≤ p (b+m)) (corte : 2^d ≤ g)
    (j : Nat) (caben : p (j+m) < p j + 2^d) : False := by
  have := dist j
  omega

-- Cota uniforme aun en el supuesto óptimo de que baste un único sitio.
theorem deficit {l d : Nat} (inicio : 276206 ≤ l) (tope : d ≤ 52) :
    2371*(l+8+d)+125843 ≤ 10000*(23715*l/100000+14) := by
  omega

theorem coste {s l m z : Nat} (hs : 32 ≤ s) (hm : 1 ≤ m) (hz : 2^32 ≤ z) :
    2^(s+14) < 25781*(m*z*2^(s-32)+2)+l+22 := by
  have h : 2^32 ≤ m*z := Nat.le_trans hz (Nat.le_mul_of_pos_left _ hm)
  have r := Nat.mul_le_mul_right (2^(s-32)) h
  rw [← Nat.pow_add,show 32+(s-32)=s by omega] at r
  rw [Nat.pow_add,show 2^14=16384 by decide]
  omega

theorem fuera2371 {l d m z : Nat} (inicio : 276206 ≤ l) (tope : d ≤ 52)
    (hm : 1 ≤ m) (hz : 2^32 ≤ z) :
    2^(2371*(l+8+d)+400) <
    (25781*(m*z*2^(23715*l/100000-32)+2)+l+22)^10000 := by
  have h := coste (s:=23715*l/100000) (l:=l) (by omega) hm hz
  have t := Nat.pow_le_pow_left (Nat.le_of_lt h) 10000
  rw [← Nat.pow_mul] at t
  apply Nat.lt_of_lt_of_le _ t
  apply Nat.pow_lt_pow_right (by decide)
  have := deficit inicio tope
  omega

#print axioms mismaTerna
#print axioms noCaben
#print axioms deficit
#print axioms coste
#print axioms fuera2371
end Franjas.Una.Terminal
