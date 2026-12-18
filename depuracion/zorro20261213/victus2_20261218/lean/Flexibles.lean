import Criterio

/-!
Transferencia armónica con errores de invariancia. Todas las sustituciones
afines que se usan para restringir una serie tienen pendiente positiva.
Se vuelven a verificar las palabras originales exigiendo también esa
condición en las aristas libres.
-/
namespace Auditoria.Flexibles
open Rutas CollatzPosDens.Level.FixedTime
noncomputable section

def Defecto (f : ℕ → ℝ) := Casi (fun n => f (tmap n)) f

variable {C f : ℕ → ℝ} {x y z : Afin} {m r a b d : ℕ}

lemma impar (hf : Defecto f) (u v : ℕ) (hu : 0 < u) (hv : 0 < v) :
    Casi (fun n => indices f (u*n+v)) (fun n => f (3*(u*n+v)-1)) := by
  have h := Casi.restricta hf (by omega : 0 < 2*u) (2*v-1)
  have e (n : ℕ) : 2*u*n+(2*v-1) = 2*(u*n+v)-1 := by
    rw [Nat.mul_add, ← Nat.mul_assoc]
    omega
  have t (n : ℕ) : tmap (2*(u*n+v)-1) = 3*(u*n+v)-1 := by
    unfold tmap
    split <;> omega
  simp only [e,t] at h
  exact h.simetria

lemma mitad (hf : Defecto f) (u v : ℕ) (hu : 0 < u) :
    Casi (fun n => f (u*n+v)) (fun n => f (2*(u*n+v))) := by
  have h := Casi.restricta hf (by omega : 0 < 2*u) (2*v)
  have e (n : ℕ) : 2*u*n+2*v = 2*(u*n+v) := by ring
  have t (n : ℕ) : tmap (2*(u*n+v)) = u*n+v := by simp [tmap]
  simp only [e,t] at h
  exact h

def LeyAlta (C : ℕ → ℝ) := ∀ x y : Afin, 0 < x.1 → libre x y = true →
    Casi (fun n => C (ev x n)) (fun n => C (ev y n))

theorem ley (hf : Defecto f) : LeyAlta (indices f) := by
  rintro ⟨u,v⟩ ⟨s,t⟩ hu e
  simp only [libre,decide_eq_true_eq] at e
  simp only [ev] at hu ⊢
  have hv := e.1
  refine (impar hf u v hu hv).cadena ?_
  rcases e.2 with ⟨g,h⟩|⟨g,h⟩|⟨g,h⟩
  · have e₁ (n : ℕ) : 3*u*n+(3*v-1)=3*(u*n+v)-1 := by
      rw [Nat.mul_add, ← Nat.mul_assoc]
      omega
    have e₂ (n : ℕ) : 6*u*n+2*(3*v-1)=2*(3*(u*n+v)-1) := by
      rw [← e₁]
      ring
    have e₃ (n : ℕ) : 3*(s*n+t)-1=2*(2*(3*(u*n+v)-1)) := by
      rw [← g]
      simp only [Nat.mul_add, Nat.mul_assoc]
      omega
    have l := mitad hf (3*u) (3*v-1) (by omega)
    have k := mitad hf (6*u) (2*(3*v-1)) (by omega)
    have j := impar hf s t (by omega) (by omega)
    simp only [e₁] at l
    simp only [e₂] at k
    simp only [e₃] at j
    exact (l.cadena k).cadena j.simetria
  · have e₁ (n : ℕ) : 2*s*n+(2*t-1)=2*(s*n+t)-1 := by
      rw [Nat.mul_add, ← Nat.mul_assoc]
      omega
    have e₂ (n : ℕ) : 3*(u*n+v)-1=2*(2*(s*n+t)-1) := by
      have := congrArg (fun w => w*n) g
      simp only [Nat.mul_assoc] at this
      omega
    have l := mitad hf (2*s) (2*t-1) (by omega)
    simp only [e₁] at l
    simp only [indices,e₂]
    exact l.simetria
  · apply Casi.exacta
    intro n
    unfold indices
    simp only [Nat.mul_add,← Nat.mul_assoc,g,h]

def aristaAlta (m r : ℕ) (x y : Afin) :=
  decide (0 < x.1 ∧ 0 < y.1) && arista m r x y

def valida (m r : ℕ) (x z : Afin) : List Afin → Bool
  | [] => aristaAlta m r x z
  | y :: l => aristaAlta m r x y && valida m r y z l

lemma consulta_alta (hc : LeyAlta C) (hs : Fila C m r)
    (e : consulta m r x y = true) :
    Casi (fun n => C (ev x n)) (fun n => C (ev y n)) := by
  simp only [consulta,decide_eq_true_eq] at e
  obtain ⟨u,v,g,h,t⟩ := e
  have h₁ : m*(x.1/m)=x.1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero g)
  have h₂ : m*(x.2/m)+r=x.2 := by rw [← h]; exact Nat.div_add_mod _ _
  have h₃ : 0 < x.1/m := by
    by_contra! hj
    rw [Nat.eq_zero_of_le_zero hj,mul_zero] at h₁
    omega
  have eq (n : ℕ) : m*(x.1/m*n+x.2/m)+r = ev x n := by
    rw [Nat.mul_add,← Nat.mul_assoc,h₁,Nat.add_assoc,h₂]
    rfl
  have hh := Casi.restricta hs h₃ (x.2/m)
  simp only [eq] at hh
  apply hh.cadena
  rcases t with ⟨ha,hb⟩|⟨ha,hb⟩
  · apply Casi.exacta
    intro n
    simp only [ev,ha,hb,Nat.mul_add,← Nat.mul_assoc]
  · have l : libre (2*x.1,2*x.2) y = true := by
      simp only [libre,decide_eq_true_eq]
      exact ⟨by omega, Or.inr (Or.inr ⟨by omega,by omega⟩)⟩
    have h' := hc _ _ (by simp; omega) l
    simp only [ev,Nat.mul_add,←Nat.mul_assoc] at h' ⊢
    exact h'

lemma paso (hc : LeyAlta C) (hs : Fila C m r)
    (e : aristaAlta m r x y = true) :
    Casi (fun n => C (ev x n)) (fun n => C (ev y n)) := by
  simp only [aristaAlta, arista, Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at e
  obtain ⟨⟨u,v⟩,((e|e)|e)|e⟩ := e
  · exact hc _ _ u e
  · exact (hc _ _ v e).simetria
  · exact consulta_alta hc hs e
  · exact (consulta_alta hc hs e).simetria

lemma camino_alto (hc : LeyAlta C) (hs : Fila C m r) {l : List Afin}
    (e : valida m r x z l = true) :
    Casi (fun n => C (ev x n)) (fun n => C (ev z n)) := by
  induction l generalizing x with
  | nil => exact paso hc hs e
  | cons y l ih =>
    simp only [valida,Bool.and_eq_true] at e
    exact (paso hc hs e.1).cadena (ih e.2)

theorem certificado (hc : LeyAlta C) (_hm : 0 < m) (hs : Fila C m r)
    (hd : d ≤ 2*b) (l : List Afin)
    (e : valida m r (a,b) (2*a,2*b-d) l = true) : Hoja C d a b := by
  have h := camino_alto hc hs e
  have hz (v : ℕ) : ev (2*a,2*b-d) v = 2*(a*v+b)-d := by
    simp only [ev,Nat.mul_add,← Nat.mul_assoc]
    omega
  simp only [hz] at h
  exact h

#print axioms ley
#print axioms certificado
end
end Auditoria.Flexibles
