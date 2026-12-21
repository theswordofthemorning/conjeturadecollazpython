import CentroSocio

/- Realización en orígenes arbitrariamente grandes del centro hallado.
   Se imponen los H impares del origen y t impares del socio. -/
namespace ImparesSocio
open Salidas Reinicios
variable {H B P L m x a v z q r t s k u M X n : ℕ}

theorem resuelve (c : Nat.Coprime a n) (hn : 0<n) (u : ℕ) :
    ∃ b, n ∣ a*b+u := by
  by_cases e : n=1
  · exact ⟨0,by simp [e]⟩
  obtain ⟨m,_,h⟩ := Nat.exists_mul_mod_eq_one_of_coprime c (by omega)
  have hi : a*m ≡ 1 [MOD n] := by
    unfold Nat.ModEq
    rwa [Nat.mod_eq_of_lt (show 1<n by omega)]
  let w := n*u-u
  have hw : w+u=n*u := Nat.sub_add_cancel (by exact Nat.le_mul_of_pos_left _ hn)
  have eq := (hi.mul_right w).add_right u
  rw [mul_assoc,one_mul,hw] at eq
  exact ⟨m*w,(eq.dvd_iff (dvd_refl _)).mpr (dvd_mul_right _ _)⟩

theorem elige (B H t L r N : ℕ) :
    ∃ X, N<X ∧ 2^H ∣ 3^B*X+1 ∧ 3^t ∣ 2^L*X+(r+1) := by
  obtain ⟨a,ha⟩ := resuelve ((show Nat.Coprime 3 2 by decide).pow B H) (by positivity) 1
  obtain ⟨b,hb⟩ := resuelve ((show Nat.Coprime 2 3 by decide).pow L t) (by positivity) (r+1)
  obtain ⟨c,hc,hd⟩ := Nat.chineseRemainder ((show Nat.Coprime 2 3 by decide).pow H t) a b
  let X := (2^H*3^t)*(N+1)+c
  have big : N<X := by
    have h : N+1 ≤ (2^H*3^t)*(N+1) := Nat.le_mul_of_pos_left _ (by positivity)
    unfold X
    omega
  have hm : X ≡ c [MOD 2^H*3^t] := Nat.ModEq.modulus_mul_add
  have f := ((hm.of_dvd (dvd_mul_right _ _)).trans hc).mul_left (3^B)
  have g := ((hm.of_dvd (dvd_mul_left _ _)).trans hd).mul_left (2^L)
  exact ⟨X,big,((f.add_right 1).dvd_iff (dvd_refl _)).mpr ha,
    ((g.add_right (r+1)).dvd_iff (dvd_refl _)).mpr hb⟩

theorem final (c : Centro B H L r s) (h : x+1=2^H*v) :
    iterar H (iterar L r+3^s*x) = iterar H x := by
  obtain ⟨_,_,_,hu,hf,hw⟩ := c
  have he : iterar L r + 3^s*x + (3^s-iterar L r) = 2^H*(3^s*v) := by
    rw [mul_left_comm,←h,mul_add,mul_one]
    omega
  have b := PuenteFases.traslado H _ _ _ (by omega) he
  rw [hf,←mul_assoc,←pow_add,hw,←racha h] at b
  exact Nat.add_right_cancel b

theorem construye (c : Centro B H L r s) (h : 2^(L+t) < 3^(B+t))
    (hx : 2^H ∣ 3^B*X+1) (hm : 3^t ∣ 2^L*X+(r+1))
    (hb : 2^t*(r+1)<X) : ∃ m, Encuentro B H (L+t) (3^B*X) m := by
  obtain ⟨v,hv⟩ := hm
  have hp : 1 < 2^t*v := by
    have hr := c.1
    by_contra! a
    have k : v ≤ 2^t*v := Nat.le_mul_of_pos_left _ (by positivity)
    have nv : v≠0 := by intro e;rw [e,mul_zero] at hv;omega
    have g : 2^t ≤ 2^t*v := Nat.le_mul_of_pos_right _ (by omega)
    have ht : t=0 := by
      by_contra! hl
      have : 2^1 ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [ht,pow_zero,one_mul] at hv
    omega
  let m := 2^t*v-1
  have mp : m+1=2^t*v := by unfold m; omega
  have hl : m<3^B*X := by
    have w := Nat.mul_le_mul_right X h
    rw [Nat.succ_mul] at w
    apply Nat.lt_of_mul_lt_mul_left (a:=3^t)
    calc
      _ < 3^t*(m+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = 2^t*(3^t*v) := by rw [mp];ring
      _ = 2^(L+t)*X + 2^t*(r+1) := by rw [←hv,pow_add];ring
      _ < 2^(L+t)*X + X := by omega
      _ ≤ 3^(B+t)*X := w
      _ = _ := by rw [pow_add];ring
  refine ⟨m,by omega,hl,dvd_mul_right _ _,hx,?_⟩
  obtain ⟨a,ha⟩ := hx
  have start : iterar t m = r+2^L*X := by
    have e := racha mp
    omega
  rw [add_comm L t,Salidas.sumar,Salidas.sumar,start,(alzar L r X).1,c.2.2.1,
      pow_add,mul_comm (3^B),mul_assoc]
  exact final c ha

theorem suficiente (h : Posible B H P) (N : ℕ) :
    ∃ x>N, ∃ m, Encuentro B H P x m := by
  obtain ⟨L,r,s,c,hl,e⟩ := h
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hl
  subst P
  rw [Nat.add_sub_cancel_left] at e
  obtain ⟨X,b,hx,hm⟩ := elige B H t L r (N+2^t*(r+1))
  have big : X ≤ 3^B*X := Nat.le_mul_of_pos_left _ (by positivity)
  exact ⟨_,by show N<3^B*X;omega,construye c e hx hm (by omega)⟩

theorem caracterizacion (hb : 0<B) :
    (∃ x m, Encuentro B H P x m) ↔ Posible B H P := by
  refine ⟨?_,fun p => ?_⟩
  · rintro ⟨x,m,e⟩
    exact necesario hb e
  · obtain ⟨x,_,m,e⟩ := suficiente p 0
    exact ⟨x,m,e⟩

end ImparesSocio
#print axioms ImparesSocio.suficiente
#print axioms ImparesSocio.caracterizacion
