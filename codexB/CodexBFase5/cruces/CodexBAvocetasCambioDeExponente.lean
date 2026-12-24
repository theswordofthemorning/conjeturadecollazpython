import CodexBAvocetasLaRectaDelEncuentro

/- Codex B · R722 · Avocetas. Cambiar la escala por otra alta del mismo resto conserva la validez del encuentro y su palabra binaria. -/
namespace CodexBAvocetasCambioDeExponente
open Salidas (iterar)
open Reinicios (peso)
open CodexBAvocetasRestosDeUnaRecta (dif resto comienzo margen)
open CodexBAvocetasConservarElInterior (interior)
open CodexBAvocetasLaRectaDelEncuentro
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

structure Datos (n C M p q w y : ℕ) : Prop where
  unidad : y%3≠0
  izquierda : M<y
  derecha : y+M<C*w
  cita : iterar n (y+C*w*p)=y+C*w*q

variable {n C M p q w y x s v : ℕ} {t : ℤ}

theorem desplaza (f : (v:ℤ)=y+coef n x C p q*t)
    (u : (s:ℤ)-w=dif n x*t) :
    (y+C*w*p)%2^n=(v+C*s*p)%2^n := by
  apply (Nat.modEq_iff_dvd).mpr
  refine ⟨(C:ℤ)*(q-p)*t,?_⟩
  push_cast
  unfold coef at f
  unfold dif at u
  linear_combination f+(C:ℤ)*p*u

theorem unidad (b : 3 ∣ C) (h : y%3≠0) (f : (v:ℤ)=y+coef n x C p q*t) :
    v%3≠0 := by
  have e : y ≡ v [MOD 3] := by
    apply Nat.modEq_iff_dvd.mpr
    obtain ⟨k,rfl⟩ := b
    rw [f,coef]
    push_cast
    exact ⟨(k:ℤ)*(2^n*q-3^peso n x*p)*t,by ring⟩
  unfold Nat.ModEq at e
  exact fun a=>h (e.trans a)

theorem transporta (l : 0<n) (b : 3∣C) (h : Datos n C M p q w y)
    (f : 3^comienzo n M≤w) (g : 3^comienzo n M≤s)
    (r : w ≡ s [MOD modulo n (y+C*w*p)]) :
    ∃ v, Datos n C M p q s v ∧ (y+C*w*p)%2^n=(v+C*s*p)%2^n := by
  let x := y+C*w*p
  have m : dif n x ∣ (s:ℤ)-w := by
    rw [←Int.natAbs_dvd]
    exact Nat.modEq_iff_dvd.mp r
  obtain ⟨t,u⟩ := m
  let z := (y:ℤ)+coef n x C p q*t
  have e := (recta (n:=n) (q:=q) (show x=y+C*w*p from rfl)).mp h.cita
  have a : dif n x*z=coef n x C p q*s-resto n x := by
    unfold z
    linear_combination e-coef n x C p q*u
  have i := interior (positivo l x) (by exact_mod_cast h.izquierda : (M:ℤ)<y)
    (by exact_mod_cast h.derecha : (y:ℤ)+M<(C:ℤ)*w) ((margen (le_refl (comienzo n M)) x).trans_le
      (by exact_mod_cast f)) ((margen (le_refl (comienzo n M)) x).trans_le (by exact_mod_cast g)) e a
  let v := z.toNat
  have t₀ : (v:ℤ)=z := Int.toNat_of_nonneg (by omega)
  have t₁ : (v:ℤ)=(y:ℤ)+coef n x C p q*t := t₀
  rw [←t₀] at i a
  refine ⟨v,⟨unidad b h.unidad t₁,by exact_mod_cast i.1,by exact_mod_cast i.2,?_⟩,desplaza t₁ u⟩
  obtain ⟨c,d⟩ := constantes (desplaza t₁ u)
  apply (recta rfl).mpr
  unfold dif coef at a ⊢
  unfold x at a
  rwa [←c,←d]


abbrev Admisible (n C M p q w y : ℕ) := Datos n C M p q (3^w) y

theorem cambia (l : 0<n) (b : 3∣C) (h : Admisible n C M p q w y)
    (f : comienzo n M≤w) (g : comienzo n M≤s)
    (r : 3^w ≡ 3^s [MOD modulo n (y+C*3^w*p)]) :
    ∃ v, Admisible n C M p q s v := by
  obtain ⟨v,t,_⟩ := transporta l b h (Nat.pow_le_pow_right (by decide) f)
    (Nat.pow_le_pow_right (by decide) g) r
  exact ⟨v,t⟩

end CodexBAvocetasCambioDeExponente
#print axioms CodexBAvocetasCambioDeExponente.desplaza
#print axioms CodexBAvocetasCambioDeExponente.unidad
#print axioms CodexBAvocetasCambioDeExponente.transporta
#print axioms CodexBAvocetasCambioDeExponente.cambia
