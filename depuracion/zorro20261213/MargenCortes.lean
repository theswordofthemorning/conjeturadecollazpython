/- Dos cortes del retorno estrecho. Se conservan por separado los
   márgenes de catorce y trece bits obtenidos por los recuentos. -/
import RazonLocal
namespace Franjas.Parejas
open Estrecha
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 290000

theorem parteCupo {l c x y k a : Nat} (h : c≤l)
    (p : 2^14*x≤a*2^(23735*c/100000))
    (s : 2^(14*k)*y≤3^k*techo 23735 16 (l-c)) :
    2^(14*(k+1))*(x*y) ≤ a*(3^k*techo 23735 16 l) := by
  have t : 23735*c+23735*(l-c)=23735*l := by
    rw [←Nat.mul_add, Nat.add_sub_of_le h]
  have u : 2^(23735*c/100000)*techo 23735 16 (l-c)≤techo 23735 16 l := by
    unfold techo
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ = 2^14*x*(2^(14*k)*y) := by rw [Nat.mul_add,Nat.mul_one,Nat.pow_add]; ac_rfl
    _ ≤ a*2^(23735*c/100000)*(3^k*techo 23735 16 (l-c)) := Nat.mul_le_mul p s
    _ = a*(3^k*(2^(23735*c/100000)*techo 23735 16 (l-c))) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ u)

theorem rondas {N : Nat → Nat}
    (cota : ∀ l, N l≤techo 23735 16 l)
    (iz : N 125743≤2^29831) (de : N 126797≤2^30082)
    (paso : ∀ l, 126797<l →
      N l≤N 125743*N (l-125743)+N 126797*N (l-126797)) :
    ∀ k l, 126797*k<l → 2^(14*k)*N l≤3^k*techo 23735 16 l := by
  intro k
  induction k with
  | zero => intro l _; simpa using cota l
  | succ k ih =>
    intro l h
    rw [Nat.mul_add,Nat.mul_one] at h
    have p : 2^14*N 125743≤1*2^(23735*125743/100000) := by
      apply Nat.le_trans (Nat.mul_le_mul_left _ iz)
      rw [← Nat.pow_add]
      exact Nat.le_refl _
    have q : 2^14*N 126797≤2*2^(23735*126797/100000) := by
      apply Nat.le_trans (Nat.mul_le_mul_left _ de)
      rw [← Nat.pow_add]
      exact Nat.le_refl _
    have a := parteCupo (by omega : 125743≤l) p (ih (l-125743) (by omega))
    have b := parteCupo (by omega : 126797≤l) q (ih (l-126797) (by omega))
    apply Nat.le_trans (Nat.mul_le_mul_left _ (paso l (by omega)))
    rw [Nat.mul_add (2^_), show 3^(k+1)=3*3^k from Nat.pow_succ', Nat.mul_assoc 3]
    omega

theorem dosCortes {L N : Nat} (l : 275985≤L)
    (h : 2^(14*2)*N≤3^2*techo 23735 16 L) :
    limite N L≤2^(23735*L/100000+6) := by
  let u := 23735*L/100000
  have m : u-16<2^(u-16) := Nat.lt_two_pow_self
  have w : 2^u = 2^(u-16)*65536 := by
    rw [show 65536=2^16 by decide,← Nat.pow_add,Nat.sub_add_cancel (by unfold u; omega)]
  unfold limite
  change 25781*N+L+22≤2^(u+6)
  change 2^28*N≤9*2^(u+16) at h
  rw [Nat.pow_add] at h
  rw [Nat.pow_add]
  unfold u at *
  omega

theorem minimo {q L : Nat} (a : 2^65536<q) (b : q+1≤2^(23735*L/100000+6)) :
    276095≤L := by
  have h : 65536<23735*L/100000+6 := Nat.lt_of_not_ge fun c =>
    Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<2) c) (by omega)
  omega

theorem global {q L : Nat} (a : 275985≤L) (b : q+1≤2^(23735*L/100000+6)) :
    (q+1)^8000 ≤ (2^L)^1899 ∧ q+1≤Frecuencia.tramo 2374 L := by
  constructor
  · apply Nat.le_trans (Nat.pow_le_pow_left b 8000)
    rw [←Nat.pow_mul,←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_trans b (Nat.pow_le_pow_right (by decide : 0<2) (by omega))

theorem fino {q L : Nat} (a : 275985≤L) (b : q+1≤2^(23735*L/100000+6)) :
    (q+1)^250000 ≤ (2^L)^59343 := by
  apply Nat.le_trans (Nat.pow_le_pow_left b 250000)
  rw [←Nat.pow_mul,←Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem sieteCortes {L N k : Nat} (a : 7≤k) (b : 126797*k<L)
    (c : L≤126797*(k+1)) (h : 2^(14*k)*N≤3^k*techo 23735 16 L) :
    limite N L ≤ Frecuencia.tramo 2373 L := by
  let s := 23735*L/100000
  let w := s+16-12*k
  have x := Nat.pow_le_pow_left (by decide : 3≤2^2) k
  rw [← Nat.pow_mul] at x
  have t := Nat.le_trans h (Nat.mul_le_mul_right (techo 23735 16 L) x)
  unfold techo at t
  rw [← Nat.pow_add] at t
  have m : 2*k+(23735*L/100000+16)=14*k+w := by unfold w s; omega
  rw [m,Nat.pow_add 2 (14*k)] at t
  have u := Nat.le_of_mul_le_mul_left t (Nat.two_pow_pos _)
  have v : L+22 ≤ 2^w := by
    have y : 2^w = 2^(w-5)*32 := by
      rw [show 32=2^5 by decide,←Nat.pow_add,Nat.sub_add_cancel (by unfold w s; omega)]
    rw [y]
    have p : w-5 < 2^(w-5) := Nat.lt_two_pow_self
    unfold w s at *
    omega
  have z : limite N L≤2^(w+15) := by
    unfold limite
    rw [Nat.pow_add]
    omega
  exact Nat.le_trans z (Nat.pow_le_pow_right (by decide : 0<2) (by unfold w s; omega))

theorem razon2373 {V P D : Nat}
    (a : 16*D<10000*P) (b : 10000*P<94*D)
    (c : 20000*P+52*D<10000*V) (d : 10000*V<30000*P+153*D) :
    16*V<201*P ∧ 120*P<47*V := by omega

open Salidas Reinicios AlturaVecinas Capas Plazos Escala Umbral Cuenta

-- Interfaz con el fallo físico. La inyección en códigos y los dos cálculos
-- finitos quedan como hipótesis, al igual que en UmbralRetorno.
theorem necesario {n H i L : Nat} {N : Nat → Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 H)
    (a : i≤H) (e : Primera n i) (sin : ¬Afin n i 1) (ini : 512≤L)
    (al : n%2^i≤1024*2^L) (ba : 512*2^L<n%2^i)
    (cota : ∀ u, N u≤techo 23735 16 u)
    (iz : N 125743≤2^29831) (de : N 126797≤2^30082)
    (paso : ∀ u, 126797<u →
      N u≤N 125743*N (u-125743)+N 126797*N (u-126797))
    (cap : limite (N L) L ≤ i → CupoEn n (n%2^i) L (N L))
    (sep : Separa) :
    276095≤L ∧ 2^276104<n%2^i ∧
    ∃ q≤i, 2^65536<q ∧ (q+1)^250000≤(2^L)^59343 ∧ ∃ p, Brecha (n%2^i) q p := by
  have h := (requisito hn l a e sin ini al ba (cota L) cap sep).2.1
  have b := dosCortes h (rondas cota iz de paso 2 L (by omega))
  have u := Nat.le_trans b (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 23735*L/100000+6 ≤ L/3))
  obtain ⟨q,qi,t,p,m⟩ := brecha hn l a e sin al (sitio u ba) cap
  have d := excluye ini ba m (Nat.le_trans t u) (sep q p m.1 m.2.1)
  have v := minimo d (Nat.le_trans t b)
  have r : 2^276104 ≤ 512*2^L := by
    rw [show 512=2^9 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨v, Nat.lt_of_le_of_lt r ba, q, qi, d, fino h (Nat.le_trans t b), p, m⟩

#print axioms necesario
#print axioms parteCupo
#print axioms rondas
#print axioms dosCortes
#print axioms minimo
#print axioms global
#print axioms fino
#print axioms sieteCortes
#print axioms razon2373
end Franjas.Parejas
