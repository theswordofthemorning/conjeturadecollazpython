import ErrorInverso

/-!
  Etiquetamos los terminales con las dos fechas y su valor natural.
  Incluso si la raíz fuera periódica, la fecha del último enlace que
  distingue dos ramas se recupera de la etiqueta.
-/
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Narrow NewTree Finset FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section

variable {u x y j k e a d r H K D : ℕ} {v : ℕ → ℕ} {A A' m w q : ℝ}
set_option maxRecDepth 8192
set_option exponentiation.threshold 30000
variable {F : Finset ℕ} {R C X : ℕ}
variable {T L n i b : ℕ}

abbrev Ficha := ℕ × ℕ × ℕ

def Final (u X D : ℕ) (f : Ficha) :=
  f.1 ≤ D ∧ Banda u f.2.2 f.1 f.2.1 X

def De (x e : ℕ) (f : Ficha) :=
  e ≤ f.2.1 ∧ tmap^[f.2.1-e] f.2.2 = x

variable {z : ℕ} {f : Ficha} {S U : Finset Ficha}

theorem subir (h : Rama x y j k) (a : De y (e+k) f) :
    De x e f ∧ tmap^[f.2.1-e-1] f.2.2 % 2 = j := by
  obtain ⟨le,eq⟩ := a
  have hp := h.paso
  refine ⟨⟨by omega,?_⟩,?_⟩
  · rw [show f.2.1-e=k+(f.2.1-(e+k)) by omega,Function.iterate_add_apply,eq]
    exact trace_leads h.camino
  rw [show f.2.1-e-1=k-1+(f.2.1-(e+k)) by omega,Function.iterate_add_apply,eq]
  exact h.paridad

def Lote (u X D x e : ℕ) (S : Finset Ficha) :=
  ∀ f ∈ S, Final u X D f ∧ De x e f

theorem Lote.antes (h : Lote u X D y (e+k) S) (hr : Rama x y j k) :
    Lote u X D x e S := fun f hf => ⟨(h f hf).1,(subir hr (h f hf).2).1⟩

theorem Lote.junta (hs : Lote u X D y (e+k) S) (ht : Lote u X D z (e+i) U)
    (ha : Rama x y 0 k) (hb : Rama x z 1 i) :
    Lote u X D x e (S∪U) ∧ Disjoint S U := by
  constructor
  · intro f hf
    rcases mem_union.mp hf with h|h
    · exact hs.antes ha f h
    · exact ht.antes hb f h
  refine disjoint_left.mpr fun f h₁ h₂ => ?_
  have l := (subir ha (hs f h₁).2).2
  have t := (subir hb (ht f h₂).2).2
  exact Nat.zero_ne_one (l.symm.trans t)

theorem una (hr : r≤D) (hb : Banda u x r e X) : Lote u X D x e {(r,e,x)} := by
  intro f hf
  obtain rfl := mem_singleton.mp hf
  exact ⟨⟨hr,hb⟩,le_rfl,by simp⟩

theorem distinta (hx : X ≤ T) (p : Banda u x r e X) (p' : Banda u y r e X)
    (h : x%T=y%T) : x=y := by
  have a := p.distancia p'
  have b := p'.distancia p
  have h1 := Nat.mod_add_div x T
  have h2 := Nat.mod_add_div y T
  rcases lt_trichotomy (x/T) (y/T) with l|l|l
  · have he := Nat.mul_le_mul_left T l
    rw [Nat.mul_succ] at he
    omega
  · rw [l] at h1
    omega
  have he := Nat.mul_le_mul_left T l
  rw [Nat.mul_succ] at he
  omega

#print axioms subir
#print axioms Lote.junta
#print axioms distinta
end
end Ratón.Tronco
