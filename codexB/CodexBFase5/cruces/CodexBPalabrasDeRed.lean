import CodexBAbanicoDePiezas

/- Codex B · Lista finita de textos abiertos de duración exacta
   que acaban en un destino aceptado. Conserva la secuencia entera
   de etiquetas, aunque en el cálculo se sumarán sus pesos. -/
namespace CodexBPalabrasDeRed
open CodexBTextoDeUves CodexBAbanicoDePiezas
open Pieza
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
  cortas largas
variable {r s n : ℕ} {L K : List Pieza} {d : ℕ → Pieza}
  {P : ℕ → List (List Pieza)} {a : ℕ → Bool} {U : List ℕ}

def agrega (d : ℕ → Pieza) (P : ℕ → List (List Pieza)) (U : List ℕ) :=
  U.flatMap (fun t=>(P t).map (fun L=>d t::L))

def palabras (a : ℕ → Bool) : ℕ → ℕ → List (List Pieza)
  | 0,r => if a r then [[]] else []
  | 1,r => agrega (una r) (palabras a 0) (cortas r)
  | n+2,r => agrega (una r) (palabras a (n+1)) (cortas r) ++
      agrega (dos r) (palabras a n) (largas r)

theorem cabeza : L∈agrega d P U ↔ ∃ t∈U, ∃ K∈P t, d t::K=L := by
  simp only [agrega,List.mem_flatMap,List.mem_map]

theorem cero : L∈palabras a 0 r ↔ a r=true ∧ L=[] := by
  rw [palabras];split <;> simp_all

theorem una_mas (h : s∈cortas r) (g : L∈palabras a n s) :
    una r s::L∈palabras a (n+1) r := by
  cases n with
  | zero => rw [palabras];exact cabeza.mpr ⟨s,h,L,g,rfl⟩
  | succ n =>
    rw [palabras]
    exact List.mem_append_left _ (cabeza.mpr ⟨s,h,L,g,rfl⟩)

theorem dos_mas (h : s∈largas r) (g : L∈palabras a n s) :
    dos r s::L∈palabras a (n+2) r := by
  rw [palabras]
  exact List.mem_append_right _ (cabeza.mpr ⟨s,h,L,g,rfl⟩)

theorem desarma (h : L∈palabras a n r) :
    (n=0 ∧ a r=true ∧ L=[]) ∨
    (∃ m s K, n=m+1 ∧ s∈cortas r ∧ K∈palabras a m s ∧ L=una r s::K) ∨
    (∃ m s K, n=m+2 ∧ s∈largas r ∧ K∈palabras a m s ∧ L=dos r s::K) := by
  match n with
  | 0 => exact .inl ⟨rfl,cero.mp h⟩
  | 1 =>
    rw [palabras,cabeza] at h
    obtain ⟨t,p,K,g,rfl⟩ := h
    exact .inr (.inl ⟨0,t,K,rfl,p,g,rfl⟩)
  | m+2 =>
    rw [palabras,List.mem_append,cabeza,cabeza] at h
    rcases h with ⟨t,p,K,g,rfl⟩|⟨t,p,K,g,rfl⟩
    · exact .inr (.inl ⟨m+1,t,K,rfl,p,g,rfl⟩)
    exact .inr (.inr ⟨m,t,K,rfl,p,g,rfl⟩)

theorem no_repite (p : Function.Injective d) (g : U.Nodup) (h : ∀ t, (P t).Nodup) :
    (agrega d P U).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun t _=>(h t).map (fun x y e=> (List.cons.inj e).2),?_⟩
  apply List.Pairwise.imp _ g
  intro x y k
  apply List.disjoint_iff_ne.mpr
  intro u i v j e
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp i
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp j
  exact k (p (List.cons.inj e).1)

theorem distintas (a : ℕ → Bool) (n r : ℕ) : (palabras a n r).Nodup := by
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    have u (r : ℕ) : Function.Injective (una r) := by intro x y e;cases e;rfl
    have v (r : ℕ) : Function.Injective (dos r) := by intro x y e;cases e;rfl
    match n with
    | 0 => rw [palabras];split <;> simp
    | 1 => rw [palabras];exact no_repite (u r) (unicas14 r) (ih 0 (by decide))
    | m+2 =>
      rw [palabras,List.nodup_append]
      refine ⟨no_repite (u r) (unicas14 r) (ih _ (by omega)),
        no_repite (v r) (unicas28 r) (ih _ (by omega)),?_⟩
      intro x i y j e
      obtain ⟨_,_,_,_,rfl⟩ := cabeza.mp i
      obtain ⟨_,_,_,_,rfl⟩ := cabeza.mp j
      cases e

end CodexBPalabrasDeRed
#print axioms CodexBPalabrasDeRed.desarma
#print axioms CodexBPalabrasDeRed.no_repite
#print axioms CodexBPalabrasDeRed.distintas
