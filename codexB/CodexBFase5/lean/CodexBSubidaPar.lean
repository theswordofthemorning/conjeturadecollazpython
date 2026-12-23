import CodexBReservaCaja

/- Codex B · Un visitante libre para el primer sitio no divisible por 3.
   Cada entrada impar inversa usa como máximo cuatro pasos del atajo. -/
namespace CodexBSubidaPar
open Salidas Reinicios Cota CodexBVisita
variable {x z b v a u p m n h D j s K : ℕ}

theorem un_impar (q : z%2=1) (f : T z=u) :
    ∃ y l, y%3≠0 ∧ l≤3 ∧ iterar l y=u ∧ peso l y=1 := by
  by_cases p : z%3=0
  · have e : T (4*z+1)=4*u := by unfold T at f ⊢;split_ifs at * <;> omega
    refine ⟨4*z+1,3,by omega,le_rfl,?_,?_⟩
    · change T (T (T _))=_
      rw [e];unfold T;split_ifs <;> omega
    · rw [peso,e,peso,peso,peso]
      have r : T (4*u)=2*u := by unfold T;split <;> omega
      rw [r]
      omega
  exact ⟨z,1,p,by decide,f,by simp [peso,q]⟩

theorem uno (p : u%3≠0) :
    ∃ y l, y%3≠0 ∧ l≤4 ∧ iterar l y=u ∧ peso l y=1 := by
  by_cases w : u%3=2
  · let z := (2*u-1)/3
    have q : z%2=1 := by unfold z;omega
    have f : T z=u := by unfold z T;split <;> omega
    obtain ⟨y,l,h,s,t,g⟩ := un_impar q f
    exact ⟨y,l,h,by omega,t,g⟩
  let z := (4*u-1)/3
  have q : z%2=1 := by unfold z;omega
  have f : T z=2*u := by unfold z T;split <;> omega
  obtain ⟨y,l,h,s,t,g⟩ := un_impar q f
  exact ⟨y,l+1,h,by omega,by rw [CodexBVisita.paso,t];simp [T],
    by rw [sumaPeso,t,g];simp [peso]⟩

theorem inversa (p : u%3≠0) (m : ℕ) : ∃ y l, l≤4*m ∧ iterar l y=u ∧ peso l y=m := by
  induction m generalizing u with
  | zero => exact ⟨u,0,le_refl _,rfl,rfl⟩
  | succ m ih =>
    obtain ⟨z,i,q,r,e,t⟩ := uno p
    obtain ⟨y,l,g,a,b⟩ := ih q
    exact ⟨y,l+i,by omega,by rw [sumar,a,e],by rw [sumaPeso,b,a,t]⟩

theorem resuelve (g : a.Coprime b) (q : 0<b) (u : ℕ) : ∃ v, b ∣ u+a*v := by
  obtain ⟨z,w,h⟩ := Nat.chineseRemainder g 0 (b*u-u)
  obtain ⟨v,l⟩ := Nat.modEq_zero_iff_dvd.mp w
  rw [l] at h
  have r := h.add_left u
  have t := Nat.le_mul_of_pos_left u q
  rw [show u+(b*u-u)=b*u by omega] at r
  exact ⟨v,(r.dvd_iff (dvd_refl b)).mpr (Nat.dvd_mul_right _ _)⟩

theorem dos_restos (A P U L s D : ℕ) :
    ∃ v, 0<v ∧ ∀ j, let r := v+2^s*3^D*j;
                     (2^s ∣ A+3^P*r) ∧ (3^D ∣ U+2^L*r) := by
  obtain ⟨p,t⟩ := resuelve (Nat.Coprime.pow P s (by decide : Nat.Coprime 3 2)) (by positivity) A
  obtain ⟨q,r⟩ := resuelve (Nat.Coprime.pow L D (by decide : Nat.Coprime 2 3)) (by positivity) U
  obtain ⟨m,e,f⟩ := Nat.chineseRemainder (Nat.Coprime.pow s D (by decide : Nat.Coprime 2 3)) p q
  have l := ((e.mul_left (3^P)).add_left A).dvd_iff (dvd_refl (2^s))
  have w := ((f.mul_left (2^L)).add_left U).dvd_iff (dvd_refl (3^D))
  refine ⟨m+2^s*3^D,by positivity,?_⟩
  intro j
  dsimp only
  constructor
  · rw [show A+3^P*(m+2^s*3^D+2^s*3^D*j)=
        A+3^P*m+2^s*(3^P*3^D*(j+1)) by ring]
    exact Nat.dvd_add (l.mpr t) (Nat.dvd_mul_right _ _)
  · rw [show U+2^L*(m+2^s*3^D+2^s*3^D*j)=
        U+2^L*m+3^D*(2^L*2^s*(j+1)) by ring]
    exact Nat.dvd_add (w.mpr r) (Nat.dvd_mul_right _ _)

theorem potencia (k : ℕ) : 2^(2*k)*2^k ≤ 3^(2*k) := by
  rw [pow_mul,pow_mul,←mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

theorem empuja (p : 1<x) (u : iterar n z=iterar h x) (t : h≤1)
    (w : n+2≤D) (g : 3^(2*D)∣z+1) :
    ∃ y, 0<y ∧ y<x ∧ iterar (2*D+n) y=iterar h x := by
  obtain ⟨q,k⟩ := g
  have a : 0<q := by
    by_contra! m
    rw [show q=0 by omega,mul_zero] at k
    omega
  let y := 2^(2*D)*q-1
  have f : 0<2^(2*D) := by positivity
  have e := Nat.le_mul_of_pos_right (2^(2*D)) a
  have m := Nat.lt_pow_self (n:=2*D) (a:=2) (by decide)
  have r : y+1=2^(2*D)*q := by unfold y;omega
  have s : iterar (2*D) y=z := by have := ImparesSocio.racha r;omega
  have j : z+1≤2^D*x := by
    have b := CodexBFijo.cota_inicial z n
    rw [u] at b
    have l := CodexBReservaCaja.cota x h
    have g' : 2^h ≤ 2 := Nat.pow_le_pow_right (by decide) t
    have i : iterar h x ≤ 2*x := l.trans (Nat.mul_le_mul_right _ g')
    have o := b.trans (Nat.mul_le_mul_left _ i)
    have c : 0<2^n*x := by positivity
    refine le_trans ?_ (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide) w))
    rw [pow_add]
    linarith only [c,o]
  have j' : y+1≤x := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<3^(2*D) by positivity)
    calc
      _ = 2^(2*D)*(z+1) := by rw [r,k];ring
      _ ≤ 2^(2*D)*(2^D*x) := Nat.mul_le_mul_left _ j
      _ ≤ _ := by rw [←mul_assoc];exact Nat.mul_le_mul_right _ (potencia D)
  exact ⟨y,by omega,by omega,by rw [sumar,s,u]⟩

end CodexBSubidaPar

#print axioms CodexBSubidaPar.inversa
#print axioms CodexBSubidaPar.dos_restos
#print axioms CodexBSubidaPar.empuja
