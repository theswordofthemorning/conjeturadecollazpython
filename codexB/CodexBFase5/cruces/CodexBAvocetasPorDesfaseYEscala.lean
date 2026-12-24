import CodexBAvocetasCuantasColumnasPorEntrada

/- Codex B · R708 · Avocetas. Las columnas se agrupan por el resto de la rama en el reloj temprano. Al sumar se conserva el ahorro de 22 frente a 31 por paso anterior. -/
namespace CodexBAvocetasPorDesfaseYEscala
open Finset
open Salidas (iterar)
open CodexBAvocetasFilaDeUves (V)
open CodexBAvocetasCuantasColumnasPorEntrada (cota)
open CodexBAvocetasReducirLaFechaTemprana (Evento salto grande)
open CodexBAvocetasUnaEntradaPorResto (entrada admisible)
open CodexBAvocetasPalabrasCargadas (posibles pocas)
attribute [local irreducible] Salidas.T Salidas.iterar

def clave (j n u p i : ℕ) := (iterar j (V i)+salto n u*p)%2^n

variable {n j u p q : ℕ} {S : Finset ℕ}

theorem fibra (b : 4≤n) (f : ∀ i∈S, Evento j n u p q i) (r : ℕ) :
    16^j*(S.filter (fun i=>clave j n u p i=r)).card≤22^j*4 := by
  by_cases t : ∃ i∈S, clave j n u p i=r
  · obtain ⟨i,a,e⟩ := t
    apply cota (y:=iterar j (V i))
    intro z l
    obtain ⟨v,h⟩ := mem_filter.mp l
    exact entrada (by omega : 0<n) (h.trans e.symm) (f z v) (f i a)
  have z : S.filter (fun i=>clave j n u p i=r)=∅ :=
    eq_empty_of_forall_notMem (fun i h=>t ⟨i,(mem_filter.mp h).1,(mem_filter.mp h).2⟩)
  simp [z]

theorem grupo (b : 4≤n) (a : p≤3) (t : 2≤q) (f : ∀ i∈S, Evento j n u p q i) :
    16^j*S.card≤(posibles n).card*(22^j*4) := by
  have g : Set.MapsTo (clave j n u p) (↑S) (↑(posibles n)) :=
    fun i h=>admisible a t (grande b u) (f i h)
  rw [card_eq_sum_card_fiberwise g,mul_sum]
  exact (Finset.sum_le_sum (g:=fun _=>22^j*4) (fun i _=>fibra b f i)).trans
    (by rw [sum_const,smul_eq_mul])

theorem cuenta (b : 4≤n) (a : p≤3) (t : 2≤q) (f : ∀ i∈S, Evento j n u p q i) :
    16^(j+n)*S.card≤8*31^n*22^j := by
  calc
    _ = 16^n*(16^j*S.card) := by rw [pow_add];ring
    _ ≤ 16^n*((posibles n).card*(22^j*4)) := Nat.mul_le_mul_left _ (grupo b a t f)
    _ = 16^n*(posibles n).card*(22^j*4) := by ring
    _ ≤ 2*31^n*(22^j*4) := Nat.mul_le_mul_right _ (pocas n)
    _ = _ := by ring

end CodexBAvocetasPorDesfaseYEscala
#print axioms CodexBAvocetasPorDesfaseYEscala.fibra
#print axioms CodexBAvocetasPorDesfaseYEscala.grupo
#print axioms CodexBAvocetasPorDesfaseYEscala.cuenta
