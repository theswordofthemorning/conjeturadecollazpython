import ConstruyeSocio

/- Si se permite cualquier duración de la racha, basta mirar la
   referencia durante cuatro veces su número de entradas pares. -/
namespace ImparesSocio
open PuenteFases
variable {B H P k L s M r n : ℕ}

def Termina (k M s : ℕ) : Prop := referencia k M = 1 ∧ peso k M + s = k

theorem fijo (n : ℕ) : referencia n 1=1 ∧ peso n 1=n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [referencia,peso,show F 1=1 by decide,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem concatenar (n k M : ℕ) :
    referencia (k+n) M=referencia n (referencia k M) ∧
      peso (k+n) M=peso n (referencia k M)+peso k M := by
  induction k generalizing M with
  | zero => simp [peso,referencia]
  | succ k ih =>
    rw [show k+1+n=k+n+1 by omega]
    simp only [referencia,peso,(ih (F M)).1,(ih (F M)).2,add_assoc]
    constructor <;> trivial

theorem alargar (h : Termina k M s) (e : k≤n) : Termina n M s := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le e
  unfold Termina
  rw [(concatenar a k M).1,(concatenar a k M).2,h.1,(fijo a).1,(fijo a).2]
  exact ⟨rfl,by rw [add_assoc,h.2,add_comm]⟩

theorem tope (n M : ℕ) : peso n M ≤ n := by
  induction n generalizing M with
  | zero => exact le_rfl
  | succ n ih =>
    rw [peso]
    have b := ih (F M)
    omega

theorem corto (hm : 0<M) (h : Termina H M s) :
    ∃ k, Termina k M s ∧ 4^peso k M*M ≤ 3^peso k M*2^s := by
  induction H generalizing M s with
  | zero =>
    simp [Termina,referencia,peso] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨0,⟨rfl,rfl⟩,le_rfl⟩
  | succ H ih =>
    by_cases e : M=1
    · subst M
      have a := h.2
      rw [(fijo _).2] at a
      have z : s=0 := by omega
      exact ⟨0,by rw [z];exact ⟨rfl,rfl⟩,by rw [z];exact le_rfl⟩
    obtain ⟨f,g⟩ := h
    rw [peso] at g
    have p : 0<F M := by unfold F; split <;> omega
    rcases Nat.mod_two_eq_zero_or_one M with he|he
    · have num := tope H (F M)
      obtain ⟨t,rfl⟩ : ∃ t,s=t+1 := ⟨s-1,by omega⟩
      obtain ⟨k,⟨hk,wk⟩,a⟩ := ih p (s:=t) ⟨f,by omega⟩
      refine ⟨k+1,⟨hk,by rw [peso];omega⟩,?_⟩
      rw [peso,he,add_zero,pow_succ]
      have b : M=F M*2 := by unfold F;split <;> omega
      exact (by simpa only [mul_assoc,←b] using Nat.mul_le_mul_right 2 a)
    · obtain ⟨k,⟨hk,wk⟩,a⟩ := ih p (s:=s) ⟨f,by omega⟩
      refine ⟨k+1,⟨hk,by rw [peso];omega⟩,?_⟩
      have b : 4*M≤3*F M := by unfold F;split <;> omega
      rw [peso,he,pow_succ,pow_succ]
      calc
        _ = 4^peso k (F M)*(4*M) := by ring
        _ ≤ 4^peso k (F M)*(3*F M) := Nat.mul_le_mul_left _ b
        _ = 3*(4^peso k (F M)*F M) := by ring
        _ ≤ 3*(3^peso k (F M)*2^s) := Nat.mul_le_mul_left _ a
        _ = _ := by ring

theorem crecimiento (e : 3*s<n) : 3^n*2^s < 4^n := by
  obtain ⟨d,h⟩ := Nat.exists_eq_add_of_le e
  rw [show n=3*s+(1+d) by omega,pow_add 3 (3*s),pow_add 4 (3*s),pow_mul 3,pow_mul 4]
  have a : (3^3)^s*2^s ≤ (4^3)^s := by
    rw [←mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have b : 3^(1+d)<4^(1+d) := Nat.pow_lt_pow_left (by decide) (by omega)
  rw [mul_right_comm]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ a) (Nat.mul_lt_mul_of_pos_left b (by positivity))

theorem acorta (hm : 0<M) (h : Termina H M s) : Termina (4*s) M s := by
  obtain ⟨k,g,a⟩ := corto hm h
  apply alargar g
  have b := g.2
  by_contra! e
  have d := crecimiento (s:=s) (n:=peso k M) (by omega)
  exact d.not_ge ((Nat.le_mul_of_pos_right _ hm).trans a)

theorem reducir (h : Centro B H L r s) : Centro B (4*s) L r s := by
  obtain ⟨a,b,c,d,f⟩ := h
  exact ⟨a,b,c,d,acorta (by omega) f⟩

theorem sin_tope (hb : 0<B) :
    (∃ H x m, Encuentro B H P x m) ↔
    ∃ L r s, Centro B (4*s) L r s ∧ r*3^B<2^L ∧ L≤P ∧ 2^P<3^(B+(P-L)) := by
  constructor
  · rintro ⟨H,x,m,e⟩
    obtain ⟨L,r,s,c,h,a⟩ := necesario hb e
    exact ⟨L,r,s,reducir c,acotado c,h,a⟩
  · rintro ⟨L,r,s,c,_,h,a⟩
    exact ⟨_,(caracterizacion hb).mpr ⟨_,_,_,c,h,a⟩⟩

end ImparesSocio
#print axioms ImparesSocio.acorta
#print axioms ImparesSocio.sin_tope
