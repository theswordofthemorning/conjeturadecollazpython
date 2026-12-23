import CodexBCosteDelUno

/- Codex B · Dos aproximaciones vecinas bastan para certificar
   el hueco entre cualesquiera dos posiciones de toda la carta.
   Los productos de la base tienen determinante 1. -/
namespace CodexBBrechaDelMapa
open CodexBCosteDelUno (angulo)
variable {m D s t p q A P B Q : ℕ} {u v : ℤ} {U V : ℝ}
set_option maxHeartbeats 3000000

def Brecha (m D : ℕ) := ∀ s t p q : ℕ, s≤2*D → t≤2*D → (s≤D ∨ t≤D) → p≤s → q≤t →
  angulo t q < angulo s p → (p:ℝ) < 3*m*(angulo s p-angulo t q)

theorem base (h : (A:ℤ)*Q-(P:ℤ)*B=1) (s t p q m : ℕ) :
    ∃ u v : ℤ, (s:ℤ)-t=u*A+v*B ∧ (p:ℤ)-q=u*P+v*Q ∧
      3*(m:ℝ)*(angulo s p-angulo t q) =
      (u:ℝ)*(3*m*angulo A P) - (v:ℝ)*(-(3*m*angulo B Q)) := by
  let u := ((s:ℤ)-t)*Q-((p:ℤ)-q)*B
  let v := ((p:ℤ)-q)*A-((s:ℤ)-t)*P
  have l : (s:ℤ)-t=u*A+v*B := by
    rw [←mul_one ((s:ℤ)-t),←h];unfold u v;ring
  have r : (p:ℤ)-q=u*P+v*Q := by
    rw [←mul_one ((p:ℤ)-q),←h];unfold u v;ring
  refine ⟨u,v,l,r,?_⟩
  have g := congrArg (fun z : ℤ=>(z:ℝ)) l
  have e := congrArg (fun z : ℤ=>(z:ℝ)) r
  push_cast at g e
  unfold angulo
  rw [show (s:ℝ)=t+(u*A+v*B) by linarith only [g],
    show (p:ℝ)=q+(u*P+v*Q) by linarith only [e]]
  ring

theorem separa (h : s≤2*D) (l : t≤2*D) (w : s≤D ∨ t≤D)
    (a : p≤s) (b : q≤t) (c : 2*D<A+B)
    (g : (s:ℤ)-t=u*A+v*B) (e : (p:ℤ)-q=u*P+v*Q)
    (r : (D:ℝ)+P<U) (k : 0<V) (f : (2:ℝ)*D-B<V)
    (z : 0<(u:ℝ)*U-v*V) :
    (p:ℝ)<u*U-v*V := by
  have pos : 0<U := lt_of_le_of_lt (by positivity) r
  have h₁ : u≤0 ∨ v≤0 := by
    by_contra! m
    have A₁ := le_mul_of_one_le_left (Int.natCast_nonneg A) (show (1:ℤ)≤u by omega)
    have B₁ := le_mul_of_one_le_left (Int.natCast_nonneg B) (show (1:ℤ)≤v by omega)
    omega
  have h₂ : 0<u ∨ v<0 := by
    by_contra! m
    have t₁ := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast m.1 : (u:ℝ)≤0) pos.le
    have t₂ := mul_nonneg (by exact_mod_cast m.2 : (0:ℝ)≤v) k.le
    linarith only [z,t₁,t₂]
  have h₃ : 0≤u ∨ 0≤v := by
    by_contra! m
    have A₁ := mul_le_mul_of_nonneg_right (show u≤(-1:ℤ) by omega) (Int.natCast_nonneg A)
    have B₁ := mul_le_mul_of_nonneg_right (show v≤(-1:ℤ) by omega) (Int.natCast_nonneg B)
    rw [neg_one_mul] at A₁ B₁
    omega
  have v₀ : v≤0 := by omega
  have V₀ := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast v₀ : (v:ℝ)≤0) k.le
  rcases lt_trichotomy u 1 with n|rfl|n
  · have t₁ : u=0 := by omega
    subst u
    rw [zero_mul,zero_add] at g
    have t₂ := mul_le_mul_of_nonneg_right (show v≤(-1:ℤ) by omega) (Int.natCast_nonneg B)
    rw [neg_one_mul] at t₂
    have j : (p:ℝ)+B≤2*D := by exact_mod_cast (show p+B≤2*D by omega)
    have t₃ := mul_le_mul_of_nonneg_right (show (v:ℝ)≤-1 by
        exact_mod_cast (show v≤(-1:ℤ) by omega)) k.le
    push_cast
    linarith only [j,t₃,f]
  · rw [one_mul] at e
    have t₁ := mul_nonpos_of_nonpos_of_nonneg v₀ (Int.natCast_nonneg Q)
    have j : (p:ℝ)≤D+P := by exact_mod_cast (show p≤D+P by omega)
    push_cast
    linarith only [j,r,V₀]
  have j : (p:ℝ)≤2*D := by exact_mod_cast a.trans h
  have g₁ := mul_le_mul_of_nonneg_right (show (2:ℝ)≤u by
    exact_mod_cast (show (2:ℤ)≤u by omega)) pos.le
  linarith only [j,g₁,r,V₀,Nat.cast_nonneg (α:=ℝ) P]

theorem certifica (h : (A:ℤ)*Q-(P:ℤ)*B=1) (c : 2*D<A+B)
    (r : (D:ℝ)+P < 3*m*angulo A P)
    (k : 0 < -(3*(m:ℝ)*angulo B Q))
    (f : (2:ℝ)*D-B < -(3*m*angulo B Q)) : Brecha m D := by
  intro s t p q a b w x y l
  obtain ⟨u,v,g,e,z⟩ := base h s t p q m
  have pos : 0<(m:ℝ) := by
    by_contra! j
    have : (m:ℝ)=0 := le_antisymm j (Nat.cast_nonneg m)
    rw [this] at k
    linarith
  have i : 0<3*(m:ℝ)*(angulo s p-angulo t q) :=
    mul_pos (by positivity) (sub_pos.mpr l)
  rw [z] at i ⊢
  exact separa a b w x y c g e r k f i

end CodexBBrechaDelMapa
#print axioms CodexBBrechaDelMapa.base
#print axioms CodexBBrechaDelMapa.separa
#print axioms CodexBBrechaDelMapa.certifica
