import Diecinueve

/- Qué orígenes admiten el desfase 55 y cuál es el único socio posible. -/
namespace ImparesSocio
open Salidas Reinicios
variable {H s X m t L r : ℕ}

theorem potencia (t m : ℕ) :
    2^peso t m*(iterar t m+1) ≤ 3^peso t m*(m+1) := by
  induction t generalizing m with
  | zero => simp [iterar,peso]
  | succ t ih =>
    have a : 2^(m%2)*(T m+1) ≤ 3^(m%2)*(m+1) := by
      rcases Nat.mod_two_eq_zero_or_one m with e|e <;> simp [T,e] <;> omega
    rw [iterar,peso,pow_add,pow_add,mul_assoc]
    calc
      _ ≤ 2^(m%2)*(3^peso t (T m)*(T m+1)) := Nat.mul_le_mul_left _ (ih _)
      _ = 3^peso t (T m)*(2^(m%2)*(T m+1)) := by ring
      _ ≤ 3^peso t (T m)*(3^(m%2)*(m+1)) := Nat.mul_le_mul_left _ a
      _ = _ := by ring

theorem lleno (h : peso t m=t) :
    2^t*(iterar t m+1) = 3^t*(m+1) := by
  induction t generalizing m with
  | zero => simp [iterar]
  | succ t ih =>
    rw [peso] at h
    have g := Cota.tope t (T m)
    have a : 2*(T m+1) = 3*(m+1) := by unfold T;split <;> omega
    rw [pow_succ',pow_succ',iterar,mul_assoc,ih (by omega)]
    calc
      _ = 3^t*(2*(T m+1)) := by ring
      _ = _ := by rw [a];ring

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
theorem unico_centro :
    (List.range (2^39/3^19+1)).all
      (fun r => !acepta 19 39 r true || r == 251) = true := by decide +kernel

theorem unico (e : Encuentro 19 H 55 (3^19*X) m) :
    3^16*(m+1) = 2^16*(2^39*X+252) := by
  obtain ⟨L,r,s,Y,t,c,h,a,f,b⟩ := particion (by decide) e
  have l := sinCentro_ok (s:=s) true (Bool.and_eq_true_iff.mp tabla).1 (reducir c)
  have hi : L≤39 := by
    by_contra! hL
    have d := presupuesto (l:=40) (d:=16) (L:=L) (P:=t+L) (B:=19)
      (by omega) (by omega) (by rwa [Nat.add_sub_cancel]) (by decide)
    omega
  have hL : L=39 := by omega
  have ht : t=16 := by omega
  subst L t
  have hr : r≤2^39/3^19 := (Nat.le_div_iff_mul_le (by decide)).mpr (acotado c).le
  have hq := List.all_eq_true.mp unico_centro r (List.mem_range.mpr (by omega))
  have acc := (verifica (B:=19) (L:=39) (r:=r) true).mpr ⟨s,reducir c⟩
  have k : r=251 := by simpa [acc] using hq
  subst r
  have hy : X=Y := Nat.eq_of_mul_eq_mul_left (by decide) a
  subst Y
  have strong : 2^(peso 16 m+39)<3^(19+peso 16 m) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=X)
    rw [pow_add,pow_add,mul_assoc,mul_comm (3^19),mul_assoc]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))
      ((potencia 16 m).trans (Nat.mul_le_mul_left _ e.2.1))
  have pl : peso 16 m=16 := by
    have d := presupuesto (l:=39) (d:=15) (L:=39) (P:=peso 16 m+39)
      (B:=19) le_rfl (by omega) (by rwa [Nat.add_sub_cancel]) (by decide)
    have le := Cota.tope 16 m
    omega
  rw [←lleno pl,f]
  ring

theorem recibe (hH : 2≤H) (hx : 2^H ∣ 3^19*X+1) (xp : 0<X)
    (g : 3^16*(m+1) = 2^16*(2^39*X+252)) :
    Encuentro 19 H 55 (3^19*X) m := by
  have c : Centro 19 H 39 251 2 :=
    desplaza (H:=2) (by unfold Centro;decide +kernel) hH
  have hm : 2^16 ∣ m+1 :=
    (show Nat.Coprime (2^16) (3^16) by decide).dvd_of_dvd_mul_left
      ⟨_,g⟩
  obtain ⟨v,hv⟩ := hm
  have start : iterar 16 m=251+2^39*X := by
    have e := racha hv
    rw [hv,mul_left_comm] at g
    have b := Nat.eq_of_mul_eq_mul_left (by decide) g
    apply Nat.add_right_cancel (m:=1)
    rw [e,b]
    ring
  obtain ⟨b,hb⟩ := hx
  refine ⟨?_,?_,dvd_mul_right _ _,⟨b,hb⟩,?_⟩
  · linarith only [g,xp]
  · linarith only [g,xp]
  rw [show 55=16+39 by decide,Salidas.sumar,Salidas.sumar,start,(alzar 39 251 X).1,
      c.2.2.1,pow_add,mul_comm (3^19),mul_assoc]
  exact final c hb

theorem formula (hH : 2≤H) (hx : 2^H ∣ 3^19*X+1) (xp : 0<X) :
    Encuentro 19 H 55 (3^19*X) m ↔ 3^16*(m+1) = 2^16*(2^39*X+252) :=
  ⟨unico,recibe hH hx xp⟩

theorem residuo : 3^16 ∣ 2^39*X+252 ↔ X%43046721=26602515 := by
  have e : 2^39*X+252 ≡ 2^39*(X+16444206) [MOD 3^16] := by
    rw [mul_add]
    exact Nat.ModEq.add_left _ (by decide : 252 ≡ 2^39*16444206 [MOD 3^16])
  rw [e.dvd_iff (dvd_refl _)]
  have h : 3^16 ∣ 2^39*(X+16444206) ↔ 3^16 ∣ X+16444206 :=
    ⟨(show Nat.Coprime (3^16) (2^39) by decide).dvd_of_dvd_mul_left,
      fun a => dvd_mul_of_dvd_right a _⟩
  rw [h,show 3^16=43046721 by decide]
  omega

theorem clase (hH : 2≤H) (hx : 2^H ∣ 3^19*X+1) (xp : 0<X) :
    (∃ m, Encuentro 19 H 55 (3^19*X) m) ↔ X%43046721=26602515 := by
  rw [←residuo]
  constructor
  · rintro ⟨m,h⟩
    exact (show Nat.Coprime (3^16) (2^16) by decide).dvd_of_dvd_mul_left
      ⟨_,(unico h).symm⟩
  · rintro ⟨v,hv⟩
    have hn : 0<v := by
      by_contra! e
      rw [Nat.eq_zero_of_le_zero e,mul_zero] at hv
      omega
    have big : 0<2^16*v := by positivity
    refine ⟨2^16*v-1,recibe hH hx xp ?_⟩
    rw [Nat.sub_add_cancel big,hv]
    ring

end ImparesSocio
#print axioms ImparesSocio.formula
#print axioms ImparesSocio.clase
