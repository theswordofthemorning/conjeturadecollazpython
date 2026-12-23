import CodexBPrimerAnchoSinRepetidos

/- Codex B · R277. El último ancho sin repeticiones está justo
   antes de la primera repetición de un entero. Si se llega a 1
   desde x>1, el último ancho es la fecha de llegada. -/
namespace CodexBUltimoAnchoSinRepetidos
open Salidas (T iterar sumar)
open CodexBElRelojDeLasParidades (Distintos)
open CodexBPrimerAnchoSinRepetidos (Separa alcanza distintos)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
variable {x n k : ℕ}
set_option maxHeartbeats 1400000

def Ultimo (x n : ℕ) := IsGreatest {k | Separa x k} n
def Llega (x n : ℕ) := iterar n x=1 ∧ ∀ j<n, iterar j x≠1

theorem ultimo : Ultimo x n ↔ Distintos x n ∧ ¬Distintos x (n+1) := by
  constructor
  · intro h
    refine ⟨distintos h.1 le_rfl,fun p=>?_⟩
    obtain ⟨k,l,t⟩ := alcanza.mp p
    exact Nat.not_succ_le_self n (l.trans (h.2 t))
  rintro ⟨a,b⟩
  have f (k : ℕ) (u : Separa x k) : k≤n := by
    by_contra! h
    exact b (distintos u h)
  obtain ⟨k,l,t⟩ := alcanza.mp a
  obtain rfl := le_antisymm l (f k t)
  exact ⟨t,fun {k} g=>f k g⟩

theorem primero : Ultimo x n ↔ Separa x n ∧ ∃ i≤n, iterar i x = iterar (n+1) x := by
  constructor
  · intro e
    refine ⟨e.1,?_⟩
    have h := (ultimo.mp e).2
    unfold Distintos at h
    push Not at h
    obtain ⟨i,j,u,v,g⟩ := h
    have : j=n+1 := by
      by_contra g'
      exact (ultimo.mp e).1 i j u (by omega) g
    exact ⟨i,by omega,this ▸ g⟩
  rintro ⟨l,i,g,a⟩
  exact ultimo.mpr ⟨distintos l le_rfl,fun b=>b i _ (by omega) le_rfl a⟩

theorem diferentes (h : Llega x n) : Distintos x n := by
  intro i j a b v
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le b
  apply h.2 (i+u) (by omega)
  rw [sumar,v,←sumar,h.1]

theorem dos (x n : ℕ) : iterar (n+1) x=T (iterar n x) := by
  rw [sumar,iterar,iterar]

theorem vuelve (p : 1<x) (h : Llega x n) :
    0<n ∧ iterar (n-1) x=2 ∧ iterar (n+1) x=2 := by
  have c : 0<n := by
    by_contra! e
    have u := h.1
    rw [show n=0 by omega,iterar] at u
    omega
  refine ⟨c,?_,by rw [dos,h.1];decide +kernel⟩
  have v := h.1
  rw [show n=n-1+1 by omega,dos] at v
  unfold T at v
  split at v <;> omega

theorem llega (p : 1<x) : Llega x n ↔ Separa x n ∧ iterar n x=1 := by
  constructor
  · intro h
    obtain ⟨c,a,b⟩ := vuelve p h
    have e : Ultimo x n := ultimo.mpr ⟨diferentes h,
      fun g=>g (n-1) (n+1) (by omega) le_rfl (a.trans b.symm)⟩
    exact ⟨e.1,h.1⟩
  rintro ⟨e,v⟩
  exact ⟨v,fun j g f=>distintos e le_rfl j n g le_rfl (f.trans v.symm)⟩

theorem final (p : 1<x) (h : Llega x n) : Ultimo x n :=
  primero.mpr ⟨((llega p).mp h).1,n-1,by omega,(vuelve p h).2.1.trans (vuelve p h).2.2.symm⟩

end CodexBUltimoAnchoSinRepetidos
#print axioms CodexBUltimoAnchoSinRepetidos.ultimo
#print axioms CodexBUltimoAnchoSinRepetidos.primero
#print axioms CodexBUltimoAnchoSinRepetidos.diferentes
#print axioms CodexBUltimoAnchoSinRepetidos.vuelve
#print axioms CodexBUltimoAnchoSinRepetidos.llega
#print axioms CodexBUltimoAnchoSinRepetidos.final

