import CodexBAvocetasCicloDelDesfase

/- Codex B · R724 · Avocetas. Cada resto de entrada y cada estado de la escala determinan un único candidato. Se verifica directamente y se rechazan cocientes no enteros. -/
namespace CodexBAvocetasUnCandidato
open Salidas (iterar)
open CodexBAvocetasRestosDeUnaRecta (dif resto comienzo)
open CodexBAvocetasLaRectaDelEncuentro
open CodexBAvocetasCambioDeExponente (Datos Admisible transporta)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def candidato (n C p q r s : ℕ) :=
  ((coef n r C p q*s-resto n r) / dif n r).toNat

def prueba (n C M p q r s : ℕ) :=
  let y := candidato n C p q r s
  decide (y%3≠0 ∧ M<y ∧ y+M<C*s ∧ iterar n (y+C*s*p)=y+C*s*q ∧ (y+C*s*p)%2^n=r)

def Lee (n C M p q r s : ℕ) := ∃ y, Datos n C M p q s y ∧ (y+C*s*p)%2^n=r

variable {n C M p q r w y s : ℕ}

theorem fijo (l : 0<n) (h : Datos n C M p q s y) (t : (y+C*s*p)%2^n=r) :
    candidato n C p q r s=y := by
  have a := (recta (n:=n) (q:=q) (show y+C*s*p=y+C*s*p from rfl)).mp h.cita
  have u : r<2^n := t ▸ Nat.mod_lt _ (by positivity)
  have v : (y+C*s*p)%2^n=r%2^n := t.trans (Nat.mod_eq_of_lt u).symm
  obtain ⟨e,g⟩ := constantes v
  unfold dif coef at a
  rw [e,g] at a
  rw [candidato,←show dif n r*y=coef n r C p q*s-resto n r from a,
    Int.mul_ediv_cancel_left _ (positivo l r),Int.toNat_natCast]

theorem correcto (l : 0<n) (C M p q r s : ℕ) : prueba n C M p q r s=true ↔ Lee n C M p q r s := by
  simp only [prueba,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨_,⟨a,b,c,d⟩,e⟩
  rintro ⟨y,h,t⟩
  rw [fijo l h t]
  exact ⟨h.unidad,h.izquierda,h.derecha,h.cita,t⟩

theorem cambia (l : 0<n) (b : 3∣C) (f : 3^comienzo n M≤w) (g : 3^comienzo n M≤s)
    (t : w ≡ s [MOD modulo n r]) (h : Lee n C M p q r w) : Lee n C M p q r s := by
  obtain ⟨y,u,a⟩ := h
  have e := Nat.mod_lt (y+C*w*p) (by positivity : 0<2^n)
  rw [a] at e
  have z := (constantes (a.trans (Nat.mod_eq_of_lt e).symm)).1
  have v : modulo n (y+C*w*p)=modulo n r := by rw [modulo,modulo,dif,dif,z]
  obtain ⟨i,j,k⟩ := transporta l b u f g (by rw [v];exact t)
  exact ⟨i,j,k.symm.trans a⟩

end CodexBAvocetasUnCandidato
#print axioms CodexBAvocetasUnCandidato.fijo
#print axioms CodexBAvocetasUnCandidato.correcto
#print axioms CodexBAvocetasUnCandidato.cambia
