import CodexBAvocetasLasConsultasConParteAltaPositiva

/- Codex B · R1508 · Avocetas. Si el lector empieza por las unidades, cada sufijo fijo conduce a una de las respuestas de sus estados sobre la parte alta positiva. -/
namespace CodexBAvocetasLosRestosAlLeerDesdeLasUnidades
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo)
open CodexBAvocetasLosRestosDeUnLectorFinito (Finito)
open CodexBAvocetasLaCotaDelLectorConHuecos (valores acepta)
open CodexBAvocetasNingunNucleoFinito (no_finito)
open Finset
variable {a b d i j k m n p q r s t x y z B K L M N Q : ℕ}
variable {f₀ g₀ : ℕ → Prop} {R₀ S₀ : Finset (ℕ → Prop)}
open CodexBAvocetasLasConsultasConParteAltaPositiva (Caben finito no_caben corta)

def Bajas (b : ℕ) (F : ℕ → Prop) (s : ℕ) :=
  ∃g : Fin s → ℕ → Prop,(∃i,∀n>0,F n ↔ g i n) ∧
    ∀i r,r<b → ∃j,∀n>0,g i (b*n+r) ↔ g j n

theorem bloque (p : 0<b) (l : r<b^(k+1)) :
    r/b<b^k ∧ r%b<b ∧ ∀x, b^(k+1)*x+r=b*(b^k*x+r/b)+r%b := by
  rw [pow_succ] at l
  refine ⟨(Nat.div_lt_iff_lt_mul p).mpr l,Nat.mod_lt _ p,fun x=>?_⟩
  rw [pow_succ',mul_assoc,mul_add,add_assoc,Nat.div_add_mod]

theorem desde (p : 0<b) {g : Fin s → ℕ → Prop}
    (h : ∀i r,r<b → ∃j,∀n>0,g i (b*n+r) ↔ g j n)
    (l : r<b^k) (i : Fin s) : ∃j,∀n>0,g i (b^k*n+r) ↔ g j n := by
  induction k generalizing r i with
  | zero =>
    rw [pow_zero] at l
    exact ⟨i,by simp [show r=0 by omega]⟩
  | succ k ih =>
    obtain ⟨u,v,e⟩ := bloque p l
    obtain ⟨a,t⟩ := h i _ v
    obtain ⟨j,w⟩ := ih u a
    exact ⟨j,fun n b'=>by rw [e,t _ (by positivity),w n b']⟩

theorem caben (p : 0<b) (a : Bajas b f₀ s) : Caben b f₀ s := by
  classical
  obtain ⟨g,⟨i,l⟩,q⟩ := a
  refine ⟨univ.image g,card_image_le.trans (by simp),fun k r u=>?_⟩
  obtain ⟨j,t⟩ := desde p q u i
  exact ⟨g j,mem_image.mpr ⟨j,mem_univ _,rfl⟩,fun n e=>
    ((l _ (by positivity)).trans (t n e)).symm⟩

end CodexBAvocetasLosRestosAlLeerDesdeLasUnidades
#print axioms CodexBAvocetasLosRestosAlLeerDesdeLasUnidades.bloque
#print axioms CodexBAvocetasLosRestosAlLeerDesdeLasUnidades.desde
#print axioms CodexBAvocetasLosRestosAlLeerDesdeLasUnidades.caben
