import CodexBParejasOnce
import CodexBDireccionPar

/- Codex B · Las fechas T y C son diferentes. Alargar más allá
   de 28 pasos T no permite recuperar el tiempo en C ni rebajar
   el número de impares del enlace difícil. -/
namespace CodexBRelojVeintiocho
open Salidas Reinicios IgualdadIdentitaria CodexBNudoDeV CodexBParejasOnce
open CodexBUltimoBrazo CodexBDireccionPar
attribute [local irreducible] T iterar peso camino QuinceMenos.pendientes
variable {x y d m n r s : ℕ}

theorem pequeno (h : x≤5 ∨ x=8) (d : ℕ) : iterar d x≤5 ∨ iterar d x=8 := by
  induction d generalizing x with
  | zero => rwa [iterar]
  | succ d ih =>
    rw [iterar]
    apply ih
    rw [T];split <;> omega

theorem producto (v : 8 < iterar d x) :
    5^peso d x*(2^d*iterar d x)≤16^peso d x*x := by
  induction d generalizing x with
  | zero => simp only [iterar,peso,pow_zero,one_mul,le_refl]
  | succ d ih =>
    have b : 5≤x := by
      by_contra! l
      have := pequeno (x:=x) (.inl l.le) (d+1)
      omega
    rw [iterar] at v
    have f := ih v
    rw [iterar,peso,pow_succ',pow_add,pow_add]
    rcases Nat.mod_two_eq_zero_or_one x with h|h
    · rw [h,pow_zero,pow_zero,one_mul,one_mul,mul_assoc,mul_left_comm _ 2]
      apply (Nat.mul_le_mul_left 2 f).trans
      rw [mul_left_comm 2,show 2*T x=x by rw [T,ite_eq_left h];omega]
    have q : 5*(2*T x)≤16*x := by rw [T,ite_eq_right (by omega)];omega
    rw [h,pow_one,pow_one,mul_assoc,mul_assoc,mul_left_comm (5^_) 2]
    calc
      _ ≤ 5*(2*(16^peso d (T x)*T x)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ f)
      _ = 16^peso d (T x)*(5*(2*T x)) := by ring
      _ ≤ 16^peso d (T x)*(16*x) := Nat.mul_le_mul_left _ q
      _ = _ := by ring

theorem pondera {p : ℕ} (l : p≤18) (e : 5^p*y≤16^p*x) :
    5^18*y≤16^18*x := by
  have f := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 5≤16) (18-p)) e
  rwa [←mul_assoc,←mul_assoc,Nat.pow_sub_mul_pow _ l,Nat.pow_sub_mul_pow _ l] at f

theorem diecinueve (m : 28≤d) (a : 8 < iterar d x) (u : 3*x < iterar d x)
    (e : d=28 → peso d x=19) : 19≤peso d x := by
  by_cases l : d=28
  · exact (e l).ge
  by_contra! q
  have b := pondera (by omega : peso d x≤18) (producto a)
  have t := Nat.mul_le_mul_right (iterar d x)
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 29≤d))
  have := (Nat.mul_le_mul_left (5^18) t).trans b
  omega

theorem marca (p : En r x) (q : En s y) (h : Plena r s) (l : x<y)
    (v : iterar d x=V y) :
    28≤d ∧ 19≤peso d x ∧ (d+peso d x≤47 → d=28 ∧ CodexBNudoCorto.Nudo r s x y) := by
  have i := minima p q h l v
  have g : 19≤peso d x := by
    have := cuatro p
    apply diecinueve i (by rw [v,V];omega) (by rw [v,V];omega)
    intro b
    subst d
    have f := (unica p q h l le_rfl v).2
    rw [(CodexBPasoVeintiocho.pasos (CodexBCincoPuertas.cinco q.1) f).1,h.1.1]
  exact ⟨i,g,fun b=>unica p q h l (by omega) v⟩

theorem clasico (p : En r x) (q : En s y) (h : Plena r s) (l : x<y)
    (v : camino m x=2*V y) :
    46≤m ∧ (m=46 → CodexBNudoCorto.Nudo r s x y) := by
  obtain ⟨d,_,e,f⟩ := mitad v
  obtain ⟨a,b,c⟩ := marca p q h l e
  exact ⟨by omega,fun w=>(c (by omega)).2⟩

end CodexBRelojVeintiocho
#print axioms CodexBRelojVeintiocho.producto
#print axioms CodexBRelojVeintiocho.pondera
#print axioms CodexBRelojVeintiocho.marca
#print axioms CodexBRelojVeintiocho.clasico
