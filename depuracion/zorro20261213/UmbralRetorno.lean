/- Interfaz de los dos cálculos finitos. Se mantienen como hipótesis
   la separación y la codificación. L es el largo de la ventana binaria. -/
import CotasRetorno
namespace Franjas.Estrecha
open Salidas Reinicios AlturaVecinas Capas Plazos Escala Umbral Cuenta
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 280000

def Separa := ∀ q p : Nat, 0<q → 3^p<2^q → q≤2^65536 →
    (2^26*q+1)*3^p ≤ 2^26*q*2^q

theorem sitio {L N r : Nat} (c : limite N L ≤ 2^(L/3)) (b : 512*2^L<r) :
    256*(21+25781*N) ≤ r := by
  have t := Nat.le_trans c (Nat.pow_le_pow_right (by decide : 0<2) (by omega : L/3≤L))
  unfold limite at t
  omega

theorem requisito {n H i L N : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 H)
    (a : i≤H) (e : Primera n i) (sin : ¬Afin n i 1) (ini : 512≤L)
    (al : n%2^i≤1024*2^L) (ba : 512*2^L<n%2^i)
    (num : N≤techo 23735 16 L) (cap : limite N L ≤ i → CupoEn n (n%2^i) L N)
    (sep : Separa) :
    2^65536<i ∧ 275985≤L ∧ 2^275994<n%2^i ∧
    ∃ q≤i, 2^65536<q ∧ (q+1)^80≤(2^L)^19 ∧ ∃ p, Brecha (n%2^i) q p := by
  have tope : limite N L ≤ 2^(23735*L/100000+32) := coste (by decide) (by decide) num
  have reducido := Nat.le_trans tope (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 23735*L/100000+32 ≤ L/3))
  obtain ⟨q,qi,t,p,b⟩ := brecha hn l a e sin al (sitio reducido ba) cap
  have d := excluye ini ba b (Nat.le_trans t reducido) (sep q p b.1 b.2.1)
  have m := umbral d (Nat.le_trans t tope)
  have r : 2^275994 ≤ 512*2^L := by
    rw [show 512=2^9 by decide, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨Nat.lt_of_lt_of_le d qi, m, Nat.lt_of_le_of_lt r ba, q, qi, d,
    general (by omega) (Nat.le_trans t tope), p, b⟩

theorem requiereTardia {n H h i L N : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 H)
    (a : i≤H) (e : Primera n i) (sin : ¬Afin n i 1) (ini : 275985≤L)
    (hi : h≤i) (rel : i^11≤h^20) (al : n%2^i≤1024*2^L) (ba : 512*2^L<n%2^i)
    (num : N≤techo 10485 20 L) (cap : limite N L ≤ h → CupoEn n (n%2^i) L N)
    (sep : Separa) :
    ∃ q≤i, 2^65536<q ∧ (q+1)^110≤(2^L)^21 ∧ ∃ p, Brecha (n%2^i) q p := by
  have tope : limite N L ≤ 2^(10485*L/100000+36) := coste (by decide) (by decide) num
  have reducido := Nat.le_trans tope (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 10485*L/100000+36 ≤ L/3))
  obtain ⟨q,qi,t,p,b⟩ := tardia hn l a e sin hi rel al (sitio reducido ba) cap
  have v := anticipada ini (Nat.le_trans t (Nat.pow_le_pow_left tope 20))
  have j : q+1≤2^(L/3) := by
    apply Nat.le_of_not_gt
    intro z
    have u := Nat.pow_lt_pow_left z (by decide : 110 ≠ 0)
    have w := Nat.lt_of_lt_of_le u v
    rw [← Nat.pow_mul,← Nat.pow_mul] at w
    exact Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) (by omega)) w
  have d := excluye (by omega) ba b j (sep q p b.1 b.2.1)
  exact ⟨q,qi,d,v,p,b⟩

#print axioms requisito
#print axioms requiereTardia
end Franjas.Estrecha
