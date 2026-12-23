import CodexBDestinoFijoDeLasUves

/- Codex B · Infinitos mínimos de las 39 plantillas llegan al
   punto prefijado z por caminos de la red de 44. -/
namespace CodexBMinimosPorDestino
open Salidas (iterar)
open CodexBEncuentroDieciseis (viajero)
open CodexBRedDeOmar (Minima)
open CodexBPreimagenesConRelevo (llega franja pertenece cardinal_entero)
open CodexBPuntoComunDeLasUves (conserva)
open CodexBUnaUvePorFecha (minimo reduccion)
open Finset
open scoped Classical
attribute [local irreducible] Salidas.T iterar QuinceMenos.pendientes

noncomputable def candidatos (z K : ℕ) :=
  (range (K+1)).filter (fun w=>viajero w ∧ Minima w ∧ llega w z)
variable {N z K J : ℕ}

theorem cantidad (p : z%3≠0) (l : 2^72*z≤N) :
    N^3 ≤ (103040000* #(candidatos z (2^44*N)))^4*z^3 := by
  have u : #(franja z N)≤#(candidatos z (2^44*N))*460 := by
    apply reduccion (N:=N) (a:=43) (b:=44) (fun _ h=>(pertenece h).2.2)
    · exact fun _ g=>Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp g).1)
    intro w g
    obtain ⟨q,f,b,d⟩ := pertenece g
    obtain ⟨x,c,m,r⟩ := minimo w
    have v := (conserva m).mpr q
    have t : 2^29*z<w := by omega
    exact ⟨x,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (c.trans d)),v,r,
      CodexBDestinoFijoDeLasUves.conserva v m f t⟩,m⟩
  apply (cardinal_entero p (N:=N) (by omega)).trans
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

theorem arbitrarios (p : z%3≠0) (J : ℕ) : ∃ K, J < #(candidatos z K) := by
  let M := (103040000*J)^4*z^3
  let n := 2^72*z+M+1
  have h : M<n^3 := by
    have u : 0<n := by unfold n;omega
    have v : n≤n^3 := by simpa using Nat.pow_le_pow_right u (by decide : 1≤3)
    exact lt_of_lt_of_le (by unfold n;omega) v
  refine ⟨2^44*n,?_⟩
  by_contra! q
  apply h.not_ge
  exact (cantidad p (N:=n) (by unfold n;omega)).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ q) _))

theorem mayor (p : z%3≠0) (J : ℕ) :
    ∃ w>J, viajero w ∧ Minima w ∧ llega w z := by
  obtain ⟨K,l⟩ := arbitrarios p (J+1)
  by_contra! h
  have b : candidatos z K ⊆ range (J+1) := by
    intro w g
    obtain ⟨_,q,m,c⟩ := mem_filter.mp g
    exact mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt (fun a=>h _ a q m c)))
  exact l.not_ge ((card_le_card b).trans (card_range _).le)

end CodexBMinimosPorDestino
#print axioms CodexBMinimosPorDestino.cantidad
#print axioms CodexBMinimosPorDestino.arbitrarios
#print axioms CodexBMinimosPorDestino.mayor
