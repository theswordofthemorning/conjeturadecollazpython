import HormigasPaso

namespace HormigasCota
open HormigasPaso

abbrev V := Int → Int → Nat → Prop

structure Potencial (v : V) : Prop where
  entrada : ∀ d, v 0 d 20
  limites : ∀ {g d t}, v g d t → g.natAbs ≤ 6 ∧ t ≤ 24
  regla : ∀ {g d t}, v g d t → ∃ i < 2, ∃ r,
    v (altura g d i) (cambio g d i) r ∧ r + 5*(i+otro d i) ≤ t+2

def Remate : Prop :=
  ∀ g d : Int, g.natAbs≤6 → 3^((6-g.natAbs)/2)*d.natAbs ≤ 123000 → Fuerza 23 g d

def Cortos : Prop :=
  ∀ (n : Nat) (d : Int), n<13 → 3^n*d.natAbs^5 ≤ 32^n → Fuerza (n+10) 0 d

def factor (g : Int) (v n : Nat) := 3^((v+30-5*g.natAbs+2*n)/10)
def error (n : Nat) := 3^((84+2*n)/10)
def suma : Nat → Nat
  | 0 => 0
  | n+1 => 2*suma n + error n

theorem amplitud (g d : Int) (i : Nat) (hi : i<2) :
    2*(cambio g d i).natAbs ≤
      3^exponente g i (otro d i)*d.natAbs + 3^(altura g d i).natAbs := by
  let h:=altura g d i
  have hb : otro d i<2 := by unfold otro; omega
  have ac : (fijo g i (otro d i)).natAbs ≤ 3^h.natAbs := by
    have a : P (-h).toNat≤P h.natAbs := by
      unfold P
      exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (by omega))
    have b : P h.toNat≤P h.natAbs := by
      unfold P
      exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (by omega))
    have f (m n : Nat) (p : n<2) : 0≤P m*n ∧ P m*n≤P m := by
      have d : 0≤P m := Int.natCast_nonneg _
      rcases (show n=0 ∨ n=1 by omega) with e|e <;> simp [e,d]
    have c := f (-h).toNat (otro d i) hb
    have e := f h.toNat i hi
    change (P (-h).toNat*(otro d i:Int)-P h.toNat*(i:Int)).natAbs≤3^h.natAbs
    unfold P at *
    omega
  have e := congrArg Int.natAbs (doble g d i)
  rw [Int.natAbs_mul] at e
  refine Nat.le_trans (Nat.le_of_eq e) (Nat.le_trans (Int.natAbs_add_le _ _) ?_)
  rw [Int.natAbs_mul,P,Int.natAbs_natCast]
  exact Nat.add_le_add_left ac _

theorem un_paso {g d : Int} {i t r : Nat}
    (hi : i<2) (hg : g.natAbs≤6) (hh : (altura g d i).natAbs≤6)
    (hr : r ≤ 24) (p : r+5*(i+otro d i)≤t+2) (n : Nat) :
    2*(factor (altura g d i) r n*(cambio g d i).natAbs) ≤
      factor g t (n+1)*d.natAbs + error n := by
  have hb : otro d i<2 := by unfold otro; omega
  have h := (niveles g i (otro d i) hi hb).2.2.2
  unfold altura at *
  have a : factor (nivel g i (otro d i)) r n * 3^exponente g i (otro d i) ≤
      factor g t (n+1) := by
    unfold factor
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have b : factor (nivel g i (otro d i)) r n * 3^(nivel g i (otro d i)).natAbs ≤
      error n := by
    unfold factor error
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.mul_left_comm 2]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (amplitud g d i hi)) ?_
  rw [Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ a) b

theorem cinco (n : Nat) : suma (n+5) = 3*suma n + 242757*2^n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have h : error (n+5) = 3*error n := by
      unfold error
      rw [show (84+2*(n+5))/10=1+(84+2*n)/10 by omega,Nat.pow_add]
    rw [Nat.succ_add,suma,ih,h,suma,Nat.pow_succ]
    omega

theorem errores (n : Nat) : suma n ≤ 8500*2^n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n<5
    · have c : ∀ x < 5, suma x ≤ 8500*2^x := by decide +kernel
      exact c n h
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 5≤n by omega)
    rw [show n=m+5 by omega,cinco,Nat.pow_add]
    have u := ih m (by omega)
    omega

theorem coste {n d : Nat} (h : 3^(n+13)*d^5 ≤ 32^(n+13)) :
    factor 0 20 n * d ≤ 114500*2^n := by
  have e : 3^12*32^13 ≤ 114500^5 := by decide +kernel
  have a : (factor 0 20 n)^5 ≤ 3^12*3^(n+13) := by
    unfold factor
    rw [←Nat.pow_mul,←Nat.pow_add]
    simp only [Int.natAbs_zero]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have b : (factor 0 20 n*d)^5 ≤ (114500*2^n)^5 := by
    rw [Nat.mul_pow,Nat.mul_pow]
    refine Nat.le_trans (Nat.mul_le_mul_right _ a) ?_
    rw [Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ h) ?_
    rw [Nat.pow_add,Nat.mul_comm (32^n),←Nat.mul_assoc,
      ←Nat.pow_mul,Nat.mul_comm n 5,Nat.pow_mul]
    exact Nat.mul_le_mul_right _ e
  apply Nat.le_of_not_gt
  intro neg
  exact Nat.not_lt_of_ge b (Nat.pow_lt_pow_left neg (by decide))

theorem cadena {v : V} (p : Potencial v) (fin : Remate)
    (n : Nat) {g d : Int} {t : Nat} (h : v g d t)
    (c : factor g t n*d.natAbs + suma n ≤ 123000*2^n) : Fuerza (n+23) g d := by
  induction n generalizing g d t with
  | zero =>
    apply fin g d (p.limites h).1
    simp only [suma,Nat.pow_zero,Nat.mul_one,Nat.add_zero] at c
    refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) c
    unfold factor
    exact Nat.pow_le_pow_right (by decide) (by omega)
  | succ n ih =>
    obtain ⟨i,hi,r,hh,f⟩:=p.regla h
    rw [Nat.succ_add]
    refine Fuerza.sigue hi (ih hh ?_)
    have e:=un_paso hi (p.limites h).1 (p.limites hh).1 (p.limites hh).2 f n
    rw [suma,Nat.pow_succ] at c
    omega

theorem logaritmo {v : V} (p : Potencial v) (fin : Remate) (c : Cortos)
    (n : Nat) (d : Int) (h : 3^n*d.natAbs^5 ≤ 32^n) : Fuerza (n+10) 0 d := by
  by_cases hn : n<13
  · exact c n d hn h
  obtain ⟨m,e⟩:=Nat.exists_eq_add_of_le (show 13≤n by omega)
  rw [show n=m+13 by omega] at h
  rw [show n+10=m+23 by omega]
  refine cadena p fin m (p.entrada d) ?_
  have f:=coste h
  have s:=errores m
  omega

#print axioms logaritmo
end HormigasCota
