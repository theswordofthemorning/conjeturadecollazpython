import CodexBRelojMixto

/- Codex B · El residuo con J unos exige un paso impar adicional.
   Al peso común más pequeño la longitud resulta exacta. -/
namespace CodexBRelojOptimo
open Salidas Reinicios CodexBTrazo CodexBResiduoTrazo CodexBVentanaTernaria
open CodexBRelojMixto
variable {x y d r J K p w i n : ℕ}

theorem unos (J : ℕ) : peso J (2^J-1)=J := by
  induction J with
  | zero => exact rfl
  | succ J h =>
    have t : 0<2^J := by positivity
    have a : T (2^(J+1)-1)=2^J-1+2^J*2 := by rw [pow_succ'];unfold T;split <;> omega
    have g : (2^(J+1)-1)%2=1 := by rw [pow_succ'];omega
    rw [peso,g,a,(alzar _ _ _).2,h,add_comm]

theorem cabe (l : i≤J) (K : ℕ) : 2^i-1<modulo J K := by
  have u : 2^i≤modulo J K :=
    (Nat.pow_le_pow_right (by decide : 0<2) l).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have t : 0<2^i := by positivity
  omega

theorem necesario (h : Todos J K r (J+d) w) (l : r<modulo J K)
    (p : 0<K+peso J r) : peso J r<w := by
  obtain ⟨x,_,a,b⟩ := h 1 (by decide)
  obtain ⟨u,e⟩ := expresa l a
  obtain ⟨t,v⟩ := corta b
  by_contra! f
  rw [show peso d (iterar J x)=0 by omega] at t
  obtain ⟨y,_,g,j⟩ := h 2 (by decide)
  obtain ⟨q,m⟩ := expresa l g
  obtain ⟨s,i⟩ := corta j
  rw [show peso d (iterar J y)=0 by omega] at s
  have r' := (e.trans m.symm).of_dvd (show 3∣3^(K+peso J r) from dvd_pow_self 3 (by omega))
  rw [(nulo d).mp t,(nulo d).mp s,mul_one] at r'
  have c := CodexBPasoTernario.unidad 1 (by decide) d
  unfold Nat.ModEq at r'
  omega

theorem fecha (h : Universal J K d w) : J≤d := by
  by_contra! p
  have q : 2^d∣modulo J K := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 p.le) _
  have k : modulo d 0=2^d := by simp [modulo]
  have m : 1<modulo J K := (Nat.one_lt_pow (by omega : J≠0) (by decide : 1<2)).trans_le
    (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨x,_,a,b⟩ := h 0 (by omega) 1 (by decide)
  have u : x%modulo d 0=0 := by rw [k,←Nat.mod_mod_of_dvd x q,a,Nat.zero_mod]
  have z := (expresa (by rw [k];positivity) u).1
  rw [b.2] at z
  have t0 : ∀ j, peso j 0=0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j e => rw [peso,show T 0=0 by decide,e]
  rw [t0] at z
  obtain ⟨y,_,t,g⟩ := h _ (cabe p.le _) 1 (by decide)
  have v : 0<2^d := by positivity
  have s : y%modulo d 0=2^d-1 := by
    rw [k,←Nat.mod_mod_of_dvd y q,t,Nat.mod_eq_of_lt (by omega)]
  have e := (expresa (by rw [k];omega) s).1
  rw [g.2,unos] at e
  have u0 : d=0 := by omega
  have := b.1
  rw [u0] at this
  change x=1 at this
  rw [this,Nat.mod_eq_of_lt m] at a
  omega

theorem minimo (l : 0<J+K) (h : Universal J K d w) : J+1≤w := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (fecha h)
  have g := necesario (h _ (cabe le_rfl K)) (cabe le_rfl K) (by rw [unos];omega)
  rw [unos] at g
  omega

theorem exacto : Universal J K d (J+1) ↔ J+largo (K+J)≤d := by
  constructor
  · intro h
    have v := cabe (J:=J) le_rfl K
    obtain ⟨x,_,_,u⟩ := h _ v 1 (by decide)
    have q := cota d x
    rw [u.2] at q
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show J≤d by omega)
    have g := paso_unico v (d:=k)
    rw [unos] at g
    exact Nat.add_le_add_left (g.mp (h _ v)) _
  intro q
  exact suficiente (n:=0) (by omega)

end CodexBRelojOptimo

#print axioms CodexBRelojOptimo.necesario
#print axioms CodexBRelojOptimo.minimo
#print axioms CodexBRelojOptimo.exacto

