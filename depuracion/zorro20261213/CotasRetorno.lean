/- Paso de las cotas finitas de los dos saltos a cualquier longitud.
   Los recuentos y la cota logarítmica son premisas explícitas. -/
import BrechaEstrecha
namespace Franjas.Estrecha
open Cuenta
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 140000

def techo (r d L : Nat) := 2^(r*L/100000+d)

theorem producto {r d L g x y : Nat} (h : g≤L) (a : 2*x≤2^(r*g/100000))
    (b : y≤techo r d (L-g)) : 2*(x*y)≤techo r d L := by
  unfold techo at *
  rw [← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul a b)
  rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have e : r*g+r*(L-g)=r*L := by rw [← Nat.mul_add, Nat.add_sub_of_le h]
  omega

theorem induccion {r d : Nat} {N : Nat → Nat}
    (base : ∀ l≤126797, N l≤techo r d l)
    (a : 2*N 125743 ≤ 2^(r*125743/100000))
    (b : 2*N 126797 ≤ 2^(r*126797/100000))
    (paso : ∀ l, 126797<l →
      N l ≤ N 125743*N (l-125743) + N 126797*N (l-126797)) :
    ∀ l, N l ≤ techo r d l := by
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    by_cases c : l≤126797
    · exact base l c
    have u := producto (L:=l) (by omega : 125743≤l) a (ih (l-125743) (by omega))
    have v := producto (L:=l) (by omega : 126797≤l) b (ih (l-126797) (by omega))
    have w := paso l (by omega)
    omega

theorem coste {r d N L : Nat} (u : 10000≤r) (v : 16≤d)
    (a : N≤techo r d L) : limite N L ≤ 2^(r*L/100000+d+16) := by
  have b := Nat.mul_le_mul_right L u
  let p := r*L/100000
  have c : p<2^p := Nat.lt_two_pow_self
  have e : 2^(p+5) ≤ techo r d L :=
    Nat.pow_le_pow_right (by decide) (by unfold p; omega)
  rw [Nat.pow_add,show 2^5=32 by decide] at e
  change 2^p*32 ≤ techo r d L at e
  have w : L+22 ≤ techo r d L := by
    unfold p at c e
    omega
  rw [Nat.pow_add _ _ 16,show 2^16=65536 by decide]
  change 25781*N+L+22 ≤ techo r d L*65536
  omega

theorem umbral {q L : Nat} (x : 2^65536<q)
    (m : q+1 ≤ 2^(23735*L/100000+32)) : 275985≤L := by
  have v : 65536 < 23735*L/100000+32 := Nat.lt_of_not_ge fun c =>
    Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<2) c) (by omega)
  omega

theorem general {q L : Nat} (h : 233017≤L)
    (m : q+1≤2^(23735*L/100000+32)) : (q+1)^80 ≤ (2^L)^19 := by
  apply Nat.le_trans (Nat.pow_le_pow_left m 80)
  rw [← Nat.pow_mul,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem anticipada {q L : Nat} (h : 275985≤L)
    (m : (q+1)^11≤(2^(10485*L/100000+36))^20) :
    (q+1)^110 ≤ (2^L)^21 := by
  have e := Nat.pow_le_pow_left m 10
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at e
  rw [← Nat.pow_mul]
  exact Nat.le_trans e (Nat.pow_le_pow_right (by decide) (by omega))

theorem excluye {q p r L : Nat} (h : 512≤L)
    (g : 512*2^L<r) (b : Brecha r q p) (pequena : q+1≤2^(L/3))
    (separa : q≤2^65536 → (2^26*q+1)*3^p ≤ 2^26*q*2^q) : 2^65536<q := by
  apply Nat.lt_of_not_ge
  intro s
  have e := b.2.2 _ (separa s)
  have u : 2^26*q+1 ≤ 2^26*(q+1) := by omega
  have v := Nat.mul_le_mul pequena (Nat.le_trans u (Nat.mul_le_mul_left (2^26) pequena))
  rw [← Nat.pow_add, ← Nat.pow_add] at v
  have y := Nat.le_trans v (Nat.pow_le_pow_right (by decide : 0<2) (by omega : L/3+(26+L/3)≤L))
  rw [Nat.mul_assoc 2] at e
  omega

#print axioms induccion
#print axioms coste
#print axioms umbral
#print axioms general
#print axioms anticipada
#print axioms excluye
end Franjas.Estrecha
