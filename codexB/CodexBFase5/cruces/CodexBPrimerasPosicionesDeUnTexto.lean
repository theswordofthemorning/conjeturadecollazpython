import CodexBCuantasPalabrasAntesDeVolver

/- Codex B · R270. En un texto se cuenta una palabra una
   sola vez, en su primera posición. La prueba no requiere
   un alfabeto finito ni una hipótesis sobre el futuro. -/
namespace CodexBPrimerasPosicionesDeUnTexto
open Finset Classical
variable {α : Type*} {s : ℕ → α} {i j r K N n t : ℕ}
set_option maxHeartbeats 1350000

def Igual (s : ℕ → α) (i j k : ℕ) := ∀ a<k, s (i+a)=s (j+a)
def Nueva (s : ℕ → α) (k j : ℕ) := ∀ i<j, ¬Igual s i j k
noncomputable def primeras (s : ℕ → α) (K N : ℕ) :=
  (range (N+1)).filter (Nueva s K)
noncomputable def cuenta (s : ℕ → α) (K N : ℕ) := (primeras s K N).card

theorem mem : j ∈ primeras s K N ↔ j≤N ∧ Nueva s K j := by
  rw [primeras,mem_filter,mem_range,Nat.lt_succ_iff]

theorem refl (s : ℕ → α) (i K : ℕ) : Igual s i i K := fun _ _=>rfl
theorem recorta (h : Igual s i j K) (l : n≤K) : Igual s i j n :=
  fun a t=>h a (by omega)
theorem simetrica (h : Igual s i j K) : Igual s j i K :=
  fun a t=>(h a t).symm
theorem junta (h : Igual s i j K) (g : Igual s j r K) : Igual s i r K :=
  fun a t=>(h a t).trans (g a t)
theorem mueve (h : Igual s i j K) (u : t+n≤K) : Igual s (i+t) (j+t) n := by
  intro a l
  rw [add_assoc,add_assoc]
  exact h _ (by omega)

theorem primera (s : ℕ → α) (K j : ℕ) : ∃ i≤j, Nueva s K i ∧ Igual s i j K := by
  have h : ∃ i, Igual s i j K := ⟨j,refl _ _ _⟩
  refine ⟨_,Nat.find_min' h (refl s j K),?_,Nat.find_spec h⟩
  intro u l e
  exact Nat.find_min h l (junta e (Nat.find_spec h))

theorem unica (a : Nueva s K i) (b : Nueva s K j) (t : Igual s i j K) : i=j := by
  rcases lt_trichotomy i j with l|l|l
  · exact False.elim (b i l t)
  · exact l
  exact False.elim (a j l (simetrica t))

theorem alarga (h : Nueva s K j) (l : K≤n) : Nueva s n j :=
  fun i t g=>h i t (recorta g l)

theorem crece (s : ℕ → α) (l : K≤n) (N : ℕ) : primeras s K N ⊆ primeras s n N := by
  intro j h
  obtain ⟨a,b⟩ := mem.mp h
  exact mem.mpr ⟨a,alarga b l⟩

theorem al_menos_una (s : ℕ → α) (K N : ℕ) : 0<cuenta s K N :=
  Nonempty.card_pos ⟨0,mem.mpr ⟨Nat.zero_le _,fun _ t=>False.elim (by omega)⟩⟩

theorem falta (h : cuenta s K N≤t) (l : t≤N) :
    ∃ i j, i<j ∧ j≤t ∧ Igual s i j K := by
  by_contra! g
  have u : range (t+1) ⊆ primeras s K N := by
    intro j v
    have w := mem_range.mp v
    exact mem.mpr ⟨by omega,fun i a=>g i j a (by omega)⟩
  have z := card_le_card u
  rw [card_range] at z
  unfold cuenta at h
  omega

theorem prolonga (h : cuenta s (K+1) N ≤ cuenta s K N)
    (a : i≤N) (b : j≤N) (g : Igual s i j K) : Igual s i j (K+1) := by
  have v := eq_of_subset_of_card_le (crece s (Nat.le_succ K) N) h
  obtain ⟨u,t,p,q⟩ := primera s (K+1) i
  obtain ⟨w,l,c,f⟩ := primera s (K+1) j
  have y : Nueva s K u := (mem.mp (v.symm ▸ mem.mpr ⟨t.trans a,p⟩ : u∈primeras s K N)).2
  have z : Nueva s K w := (mem.mp (v.symm ▸ mem.mpr ⟨l.trans b,c⟩ : w∈primeras s K N)).2
  have e := unica y z (junta (recorta q (by omega)) (junta g (simetrica (recorta f (by omega)))))
  subst w
  exact junta (simetrica q) f

end CodexBPrimerasPosicionesDeUnTexto
#print axioms CodexBPrimerasPosicionesDeUnTexto.primera
#print axioms CodexBPrimerasPosicionesDeUnTexto.unica
#print axioms CodexBPrimerasPosicionesDeUnTexto.crece
#print axioms CodexBPrimerasPosicionesDeUnTexto.falta
#print axioms CodexBPrimerasPosicionesDeUnTexto.prolonga

