import CodexBCuentaDeRodeos

/- Codex B · La pregunta de qué pares de padres admiten un
   paso protegido tiene 25 tipos si la misma etiqueta se usa
   para partir y para llegar. No se identifica a los viajeros. -/
namespace CodexBVeinticincoTipos
open Salidas (T iterar)
open Reinicios (peso)
open CodexBArranque (Padre)
open CodexBListasDeCincoNiveles (directa enlace)
open CodexBCincoNiveles (admite bloqueo entrada limitada limite)
open CodexBCuentaDeRodeos (ejemplo)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s : ℕ} {α : Type}

def reemplaza (r s : ℕ) := ∀ t, Padre t →
  (directa r t ↔ directa s t) ∧ (directa t r ↔ directa t s)

theorem exacto (a : Padre r) (b : Padre s) :
    reemplaza r s ↔ bloqueo r=bloqueo s ∧ entrada r=entrada s := by
  constructor
  · intro e
    obtain ⟨u,p,f,g⟩ := ejemplo (limite r) (limitada r)
    obtain ⟨v,q,h,k⟩ := ejemplo (limite s) (limitada s)
    have l := e u p
    have m := e v q
    rw [enlace a p,enlace b p,enlace p a,enlace p b] at l
    rw [enlace a q,enlace b q,enlace q a,enlace q b] at m
    unfold admite at l m
    omega
  rintro ⟨u,v⟩ t c
  rw [enlace a c,enlace b c,enlace c a,enlace c b,admite,admite,admite,admite,u,v]
  exact ⟨Iff.rfl,Iff.rfl⟩

def codifica (f : ℕ → α) (R : α → α → Prop) :=
  ∀ r s, Padre r → Padre s → (directa r s ↔ R (f r) (f s))

theorem distingue {f : ℕ → α} {R : α → α → Prop} (a : Padre r) (b : Padre s)
    (p : codifica f R) (g : f r=f s) : bloqueo r=bloqueo s ∧ entrada r=entrada s := by
  apply (exacto a b).mp
  intro t c
  rw [p r t a c,p s t b c,p t r c a,p t s c b,g]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem inferior [Fintype α] {f : ℕ → α} {R : α → α → Prop} (p : codifica f R) :
    25≤Fintype.card α := by
  have h (u : Fin 5 × Fin 5) := ejemplo (i:=u.1.val) (j:=u.2.val)
    (Nat.le_of_lt_succ u.1.isLt) (Nat.le_of_lt_succ u.2.isLt)
  choose t a b c using h
  have g : Function.Injective (fun u=>f (t u)) := by
    intro u v e
    obtain ⟨m,n⟩ := distingue (a u) (a v) p e
    rw [b,b] at m
    rw [c,c] at n
    exact Prod.ext (Fin.ext m) (Fin.ext n)
  have l := Fintype.card_le_of_injective _ g
  simpa using l

def codigo (r : ℕ) : Fin 5 × Fin 5 :=
    (⟨bloqueo r,Nat.lt_succ_of_le (limitada r)⟩,⟨entrada r,Nat.lt_succ_of_le (limite r)⟩)

theorem superior : codifica codigo (fun i j=>i.1≤j.2) :=
    fun _ _ a b=>enlace a b

def admite_tamano (k : ℕ) := ∃ f : ℕ → Fin k, ∃ R, codifica f R

theorem minimo : IsLeast {k : ℕ | admite_tamano k} 25 := by
  constructor
  · let e : Fin 25 ≃ Fin 5 × Fin 5 := Fintype.equivOfCardEq (by simp)
    refine ⟨fun r=>e.symm (codigo r),fun i j=>(e i).1≤(e j).2,fun r s a b=>?_⟩
    simp only [e.apply_symm_apply]
    exact superior r s a b
  rintro k ⟨_,_,e⟩
  simpa using inferior e

end CodexBVeinticincoTipos
#print axioms CodexBVeinticincoTipos.exacto
#print axioms CodexBVeinticincoTipos.superior
#print axioms CodexBVeinticincoTipos.minimo
