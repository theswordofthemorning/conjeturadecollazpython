/- Fase 3. Se usa el atajo positivo. Los relojes parten de cada origen.
   k cuenta las vueltas anteriores a la última. -/
import PuenteFases
namespace Zorro
open Salidas PuenteFases

theorem mitades (r v : Nat) : iterar r (2^r*v) = v := by
  induction r with
  | zero => simp [iterar]
  | succ r ih =>
    rw [Nat.pow_succ', Nat.mul_assoc, iterar, paso (2^r*v) (by omega), ih]

theorem par5 (x v : Nat) (h : 9*(x+5) = 16*v+5) (hv : v%2=0) :
    iterar 5 x = T v := by
  have e : x = 32*(x/32)+24 := by omega
  generalize x/32=t at *
  rw [e, iterar, paso (16*t+12) (by omega), iterar, paso (8*t+6) (by omega),
    iterar, paso (4*t+3) (by omega), iterar, paso (6*t+5) (by omega),
    iterar, paso (9*t+8) (by omega), iterar]
  unfold T
  split <;> omega

theorem impar5 (x v : Nat) (h : 3*(x+1) = 16*v+5) (hv : v%2=1) :
    iterar 5 x = T v := by
  have e : x = 32*(x/32)+6 := by omega
  generalize x/32=t at *
  rw [e, iterar, paso (16*t+3) (by omega), iterar, paso (24*t+5) (by omega),
    iterar, paso (36*t+8) (by omega), iterar, paso (18*t+4) (by omega),
    iterar, paso (9*t+2) (by omega), iterar]
  unfold T
  split <;> omega

theorem par17 (x v : Nat) (h : 81*(x+17) = 256*v+17) (hv : v%2=0) :
    iterar 9 x = T v := by
  have e : x = 512*(x/512)+432 := by omega
  generalize x/512=t at *
  rw [e, iterar, paso (256*t+216) (by omega), iterar, paso (128*t+108) (by omega),
    iterar, paso (64*t+54) (by omega), iterar, paso (32*t+27) (by omega),
    iterar, paso (48*t+41) (by omega), iterar, paso (72*t+62) (by omega),
    iterar, paso (36*t+31) (by omega), iterar, paso (54*t+47) (by omega),
    iterar, paso (81*t+71) (by omega), iterar]
  unfold T
  split <;> omega

theorem impar17 (x v : Nat) (h : 27*(x+1) = 256*v+17) (hv : v%2=1) :
    iterar 9 x = T v := by
  have e : x = 512*(x/512)+66 := by omega
  generalize x/512=t at *
  rw [e, iterar, paso (256*t+33) (by omega), iterar, paso (384*t+50) (by omega),
    iterar, paso (192*t+25) (by omega), iterar, paso (288*t+38) (by omega),
    iterar, paso (144*t+19) (by omega), iterar, paso (216*t+29) (by omega),
    iterar, paso (324*t+44) (by omega), iterar, paso (162*t+22) (by omega),
    iterar, paso (81*t+11) (by omega), iterar]
  unfold T
  split <;> omega

theorem corta17 (k n u : Nat) (h : n+41=64*(2048^k*u)) :
    iterar (6+11*k) n + 17 = 27*(2187^k*u) := by
  have h0 := traslado 6 n 41 (2048^k*u) (by decide) h
  change iterar 6 n + 17=27*(2048^k*u) at h0
  rw [←Nat.mul_assoc, Nat.mul_comm 27, Nat.mul_assoc] at h0
  rw [sumar, repetir vuelta17 k _ _ h0, ←Nat.mul_assoc, Nat.mul_comm _ 27, Nat.mul_assoc]

theorem cinco {k n u v : Nat} (hu : 0<u)
    (hn : n+5=8^(k+1)*u) (hy : 9^(k+1)*u=16*v+5) :
    ∃ m j, 0<m ∧ m<n ∧ 4*m≤n+1 ∧ (k≥1 → 8*m<n) ∧ j≤3*k+6 ∧
      iterar (3*(k+1)+5) n = iterar j m := by
  have h0 := repetir vuelta5 (k+1) n u hn
  have e : iterar (3*(k+1)) n=2^4*v := by omega
  rw [sumar, e, sumar 4 1, mitades, iterar, iterar]
  rw [Nat.pow_succ',Nat.mul_assoc] at hn hy
  have h8 : 5<8^k*u := by
    cases k with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at *; omega
    | succ k =>
      rw [Nat.pow_succ', Nat.mul_assoc]
      have h : 0<8^k*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
      omega
  rcases Nat.mod_two_eq_zero_or_one v with hv | hv
  · refine ⟨8^k*u-5, 3*k+5, by omega, by omega, by omega, by omega, by omega, ?_⟩
    have hx := repetir vuelta5 k (8^k*u-5) u (by omega)
    rw [sumar]
    symm
    apply par5 _ _ _ hv
    rw [hx, ←hy]
  · have hb : 0<4^k*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
    have h4 : 4^k*u ≤ 8^k*u :=
      Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide) _)
    have h2 : k≥1 → 2*(4^k*u) ≤ 8^k*u := by
      cases k with
      | zero => omega
      | succ k =>
        have hc : 4^k*u ≤ 8^k*u :=
          Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide) _)
        rw [Nat.pow_succ', Nat.pow_succ', Nat.mul_assoc 4, Nat.mul_assoc 8]
        omega
    refine ⟨2*(4^k*u)-1,2*k+1+5,by omega,by omega,by omega,by omega,by omega,?_⟩
    have hm : (2*(4^k*u)-1)+1=2^(2*k+1)*u := by
      rw [Nat.pow_succ',Nat.pow_mul,Nat.mul_assoc]
      change _=2*(4^k*u)
      omega
    have hx := repetir vuelta1 (2*k+1) _ _ hm
    rw [Nat.one_mul,Nat.pow_succ',Nat.pow_mul,Nat.mul_assoc] at hx
    change _ + 1=3*(9^k*u) at hx
    rw [sumar]
    symm
    apply impar5 _ _ _ hv
    rw [hx, ←hy, ←Nat.mul_assoc]
    <;> rfl

theorem diecisiete {k n u v : Nat} (hu : 0<u)
    (hn : n+17=2048^(k+1)*u) (hy : 2187^(k+1)*u=256*v+17) :
    ∃ m j, 0<m ∧ 32*m<n ∧ j≤11*k+15 ∧
      iterar (11*(k+1)+9) n = iterar j m := by
  have h0 := repetir vuelta17 (k+1) n u hn
  have e : iterar (11*(k+1)) n=2^8*v := by
    rw [hy] at h0
    exact Nat.add_right_cancel h0
  rw [sumar, e, sumar 8 1, mitades, iterar, iterar]
  clear e h0
  rw [Nat.pow_succ', Nat.mul_assoc] at hn hy
  have hb : 0<2048^k*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
  rcases Nat.mod_two_eq_zero_or_one v with hv | hv
  · refine ⟨64*(2048^k*u)-41, 6+11*k+9, by clear hy hv; omega, by clear hy hv; omega, by clear hy hv; omega, ?_⟩
    have hx := corta17 k (64*(2048^k*u)-41) u (by clear hy hv; omega)
    have hi := par17 (iterar (6+11*k) (64*(2048^k*u)-41)) v (by rw [hx, ←hy, ←Nat.mul_assoc]) hv
    rw [sumar, hi]
  · have hc : 0<128^k*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
    have hd : 128^k*u ≤ 2048^k*u :=
      Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide) _)
    refine ⟨16*(128^k*u)-1,7*k+4+9,by clear hy hv; omega,by clear hy hv; omega,by clear hy hv; omega,?_⟩
    have hm : (16*(128^k*u)-1)+1=2^(7*k+4)*u := by
      rw [Nat.pow_add, Nat.mul_comm _ (2^4), Nat.pow_mul, Nat.mul_assoc]
      change _=16*(128^k*u)
      clear hv hy
      omega
    have hx := repetir vuelta1 (7*k+4) _ _ hm
    rw [Nat.one_mul,Nat.pow_add,Nat.mul_comm _ (3^4),Nat.pow_mul,Nat.mul_assoc] at hx
    change _ + 1=81*(2187^k*u) at hx
    have hi := impar17 (iterar (7*k+4) (16*(128^k*u)-1)) v (by rw [hx, ←hy, ←Nat.mul_assoc]) hv
    rw [sumar, hi]

#print axioms mitades
#print axioms par5
#print axioms impar5
#print axioms par17
#print axioms impar17
#print axioms corta17
#print axioms cinco
#print axioms diecisiete
end Zorro
