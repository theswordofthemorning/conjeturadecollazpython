import CodexBBloque

/- Codex B · La posición de un bloque sincronizado se puede
   prescribir en cualquier progresión aritmética. -/
namespace CodexBTrasladaBloque
open Salidas Reinicios CodexBMismoPaso CodexBBloque
variable {x y d L u m r : ℕ}

theorem mueve_iff (t : ℕ) : Bloque d (x+2^d*t) L ↔ Bloque d x L := by
  refine ⟨?_,fun h=>prolonga h le_rfl t⟩
  intro h i l
  have a := h i l
  rw [add_right_comm x _ i] at a
  obtain ⟨f,g⟩ := alzar d x t
  obtain ⟨v,w⟩ := alzar d (x+i) t
  rw [Igual,f,v,g,w] at a
  have b := a.1
  rw [a.2] at b
  exact ⟨Nat.add_right_cancel b,a.2⟩

theorem cambia (h : x ≡ y [MOD 2^d]) : Bloque d x L ↔ Bloque d y L := by
  have z (n : ℕ) : Bloque d n L ↔ Bloque d (n%2^d) L :=
    by simpa only [Nat.mod_add_div] using (mueve_iff (d:=d) (x:=n%2^d) (L:=L) (n/2^d))
  rw [z x,z y,show x%2^d=y%2^d from h]

theorem posicion (J L r : ℕ) (v : Odd u) :
    ∃ d x, J≤d ∧ x<2^d*u ∧ x ≡ r [MOD 2^J*u] ∧ Bloque d x L := by
  obtain ⟨d,t,p,a⟩ := coloca r J L
  have c := Nat.coprime_two_left.mpr v
  obtain ⟨b,f,g⟩ := Nat.chineseRemainder (c.pow_left d) (r+2^J*t) r
  have h : 0<u := by obtain ⟨i,e⟩ := v;omega
  let x := b%(2^d*u)
  have k : x ≡ b [MOD 2^d*u] := Nat.mod_mod b _
  have w := (k.of_dvd (dvd_mul_right _ u)).trans f
  refine ⟨d,x,p,Nat.mod_lt b (by positivity),?_,(cambia w).mpr a⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul (c.pow_left J)).mp
  exact ⟨(w.of_dvd (Nat.pow_dvd_pow 2 p)).trans (Nat.add_mul_mod_self_left _ _ _),
    (k.of_dvd (dvd_mul_left _ _)).trans g⟩

theorem separa (l : 0<m) : ∃ J u, m=2^J*u ∧ Odd u := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
  rcases Nat.even_or_odd m with v|v
  · obtain ⟨t,rfl⟩ := v
    obtain ⟨J,u,e,g⟩ := ih t (by omega) (by omega)
    exact ⟨J+1,u,by rw [e];ring,g⟩
  exact ⟨0,m,by simp,v⟩

theorem progresion (h : 0<m) (l : r<m) (L : ℕ) :
    ∃ d x b, 0<x ∧ 0<b ∧ ∀ t, (x+b*t)%m=r ∧ Bloque d (x+b*t) L := by
  obtain ⟨J,u,rfl,v⟩ := separa h
  obtain ⟨d,x,p,_,g,f⟩ := posicion J L r v
  have k : 0<u := by obtain ⟨i,e⟩ := v;omega
  refine ⟨d,x+2^d*u,2^d*u,by positivity,by positivity,fun t=>?_⟩
  have a : x+2^d*u+2^d*u*t=x+2^d*(u*(1+t)) := by ring
  rw [a]
  refine ⟨?_,prolonga f le_rfl _⟩
  have w : x+2^d*(u*(1+t)) ≡ x [MOD 2^d*u] := by
    rw [←mul_assoc]
    exact Nat.add_mul_mod_self_left _ _ _
  exact Eq.trans ((w.of_dvd (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 p) u)).trans g)
    (Nat.mod_eq_of_lt l)

end CodexBTrasladaBloque

#print axioms CodexBTrasladaBloque.cambia
#print axioms CodexBTrasladaBloque.posicion
#print axioms CodexBTrasladaBloque.progresion

