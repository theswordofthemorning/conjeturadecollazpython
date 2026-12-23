import CodexBPotencialCaja

/- Codex B · Un inicio x congruente con 1 en suficientes tritos permanece
   pendiente a techo Cx si su racha impar inicial sale antes de ese techo. -/
namespace CodexBCaja
open Salidas CodexBVisita CodexBPrimerExceso CodexBPotencialCaja
variable {x B K s C : ℕ}

theorem pendiente (p : 1<x) (k : x≤B) (h : 2^s ∣ x+1) (l : 3^K ∣ x-1)
    (m : 4*B≤K*(x-1)) (f : B<iterar s x) : Activo B x := by
  obtain ⟨y,w⟩ := cruza f
  refine ⟨y,by omega,k,w,?_⟩
  intro z _ a r
  obtain ⟨i,e,b⟩ := CodexBEnlaceFG.punto k w
  obtain ⟨d,j,c⟩ := CodexBEnlaceFG.punto (a.le.trans k) r
  have g := CodexBPrimerExceso.mayor w
  have u := b i le_rfl
  have v := c d le_rfl
  have t : iterar d z=iterar i x := by unfold T at e j;split_ifs at e j <;> omega
  have si : i<s := by
    by_contra! q
    exact f.not_ge (b _ q)
  obtain ⟨q,z'⟩ := dvd_trans (pow_dvd_pow 2 si.le) h
  exact sin_entrada z' p l m c a t

theorem factor (s : ℕ) : (s+2)*2^s≤2*3^s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [pow_succ,pow_succ]
    linarith only [ih,show 0≤s*2^s by omega]

theorem supera (k : 0<C) (g : 2*C≤s) (h : 2^s ∣ x+1) :
    C*x < iterar s x := by
  obtain ⟨t,r⟩ := h
  have f : 0<t := by
    by_contra! l
    rw [show t=0 by omega,mul_zero] at r
    omega
  have a := ImparesSocio.racha r
  have u : C*2^s < 3^s := by
    have q := factor s
    linarith only [q,Nat.mul_le_mul_right (2^s) g,show 0<2^s by positivity]
  have w := Nat.mul_lt_mul_of_pos_right u f
  rw [mul_assoc,r.symm,a.symm] at w
  linarith only [w,k]

theorem alto (k : 0<C) (g : 2*C≤s) (h : 2^s ∣ x+1)
    (l : 3^(4*C+1) ∣ x-1) (p : 1<x) : Activo (C*x) x := by
  have u := Nat.le_of_dvd (show 0<x-1 by omega) l
  have v : 4*C+1 < 3^(4*C+1) := Nat.lt_pow_self (by decide)
  have a : 4*(C*x)≤(4*C+1)*(x-1) := by
    have w := congrArg (fun z=>4*C*z) (show x-1+1=x by omega)
    linarith only [w,u,v]
  exact pendiente p (Nat.le_mul_of_pos_left _ k) h l a (supera k g h)

end CodexBCaja

#print axioms CodexBCaja.pendiente
#print axioms CodexBCaja.supera
#print axioms CodexBCaja.alto
