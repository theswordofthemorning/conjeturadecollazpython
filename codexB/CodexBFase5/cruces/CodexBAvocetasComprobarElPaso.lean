import CodexBAvocetasRectasDeCuatroRelojes

/- Codex B · R774 · Avocetas. Se filtran las rectas que no cortan el cuadrante. Para dos posibles reuniones se calcula la separación necesaria o se conserva el caso degenerado. -/
namespace CodexBAvocetasComprobarElPaso
open CodexBAvocetasRectasDeCuatroRelojes
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def acepta (f : Recta) := decide ((f.e≤0 ∨ f.a<0 ∨ f.b<0) ∧ (0≤f.e ∨ 0<f.a ∨ 0<f.b))

def compatible (c : ℕ) (f g : Recta) :=
  let D := f.a*g.b-f.b*g.a
  let M := (g.a-g.b)*f.e-(f.a-f.b)*g.e
  let C := (c:ℤ)+16*(M/D)
  if D=0 then decide (M=0) else decide (D*(M/D)=M ∧ 9<C ∧ C%9=0)

variable {X Z c : ℕ} {f g : Recta}

theorem admite (e : f.pasa X Z) : acepta f=true := by
  rw [acepta,decide_eq_true_eq]
  unfold Recta.pasa at e
  constructor
  · by_contra! t
    have a := mul_nonneg t.2.1 (Int.natCast_nonneg X)
    have b := mul_nonneg t.2.2 (Int.natCast_nonneg Z)
    omega
  by_contra! t
  have a := mul_nonpos_of_nonpos_of_nonneg t.2.1 (Int.natCast_nonneg X)
  have b := mul_nonpos_of_nonpos_of_nonneg t.2.2 (Int.natCast_nonneg Z)
  omega

theorem admite_dos (e : f.pasa X Z) (h : g.pasa X Z)
    (l : 9<c+16*(X+Z)) (u : (c+16*(X+Z))%9=0) : compatible c f g=true := by
  let D := f.a*g.b-f.b*g.a
  let M := (g.a-g.b)*f.e-(f.a-f.b)*g.e
  have r : D*((X:ℤ)+Z)=M := by
    unfold Recta.pasa at e h
    unfold M D
    linear_combination (g.b-g.a)*e+(f.a-f.b)*h
  change (if D=0 then decide (M=0) else decide (D*(M/D)=M ∧
    9<(c:ℤ)+16*(M/D) ∧ ((c:ℤ)+16*(M/D))%9=0))=true
  split
  next a => rw [a,zero_mul] at r;exact decide_eq_true r.symm
  next a =>
    have k : M/D=(X:ℤ)+Z := by rw [←r,Int.mul_ediv_cancel_left _ a]
    rw [k,decide_eq_true_eq]
    exact ⟨r,by omega,by omega⟩

end CodexBAvocetasComprobarElPaso
#print axioms CodexBAvocetasComprobarElPaso.admite
#print axioms CodexBAvocetasComprobarElPaso.admite_dos
