import Progresiones
import Cola

/-!
  La consulta del laboratorio es finita. Se buscan sólo candidatos de la
  criba, con dos fechas independientes de C. La respuesta 0 indica vacío.
-/
namespace Lector
open Finset Filter Topology CollatzLocal CollatzLocal.Power
open Raices IgualdadIdentitaria
variable {x m n a b d : ℕ}

def visibles (x a b d : ℕ) : Finset ℕ :=
  (Letras.candidatos d).filter fun m =>
    0 < m ∧ (List.range (a+1)).any (fun i =>
      (List.range (b+1)).any (fun j => camino i x == camino j m)) = true

def leer (x a b d : ℕ) : ℕ :=
  if h : (visibles x a b d).Nonempty then (visibles x a b d).min' h else 0

theorem lectura : m ∈ visibles x a b d ↔
    m ∈ Letras.candidatos d ∧ 0<m ∧
      ∃ i ≤ a, ∃ j ≤ b, collatz^[i] x = collatz^[j] m := by
  simp only [visibles,mem_filter,List.any_eq_true,List.mem_range,beq_iff_eq,Nat.lt_succ_iff,reloj]

theorem autorizado (h : m ∈ visibles x a b d) : 0 < m ∧ Identicos x m := by
  obtain ⟨_,hp,i,_,j,_,e⟩ := lectura.mp h
  exact ⟨hp,identicos.mpr ⟨i,j,e⟩⟩

theorem leido (h : leer x a b d ≠ 0) : leer x a b d ∈ visibles x a b d := by
  unfold leer at *
  split
  · exact min'_mem _ _
  · next k => simp [k] at h

theorem vacio : leer x a b d = 0 ↔ ¬ (visibles x a b d).Nonempty := by
  constructor
  · intro he hv
    have hp := (autorizado (min'_mem _ hv)).1
    rw [leer,dite_eq_left hv] at he
    exact hp.ne' he
  · intro h
    exact dite_eq_right h

theorem coincide (hm : Minimo m) (h : m ∈ visibles x a b d) : leer x a b d = m := by
  have hv : (visibles x a b d).Nonempty := ⟨m,h⟩
  have hx := autorizado (min'_mem _ hv)
  rw [leer,dite_eq_left hv]
  exact Nat.le_antisymm (min'_le _ _ h)
    (hm.2 _ hx.1 (identicos_trans (identicos_symm (autorizado h).2) hx.2))

def Acierta (x a b d : ℕ) :=
  Minimo (leer x a b d) ∧ Identicos x (leer x a b d)

theorem limite_finito (N : ℕ) : ∃ L : ℕ, ∀ y, 0<y → y<N →
    ∃ m, Minimo m ∧ m≤y ∧ ∃ i≤L, ∃ j≤L, collatz^[i] y = collatz^[j] m := by
  induction N with
  | zero => exact ⟨0,fun _ _ hy => (Nat.not_lt_zero _ hy).elim⟩
  | succ N ih =>
    obtain ⟨L,hL⟩ := ih
    by_cases hp : 0<N
    · obtain ⟨u,hm,hu,hl⟩ := existe hp
      obtain ⟨s,t,hs⟩ := identicos.mp hu
      refine ⟨L+s+t,fun y hy h => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
      · subst y
        exact ⟨u,hm,hl,s,by omega,t,by omega,hs⟩
      obtain ⟨v,hv,he,i,hi,j,hj,ej⟩ := hL y hy e
      exact ⟨v,hv,he,i,by omega,j,by omega,ej⟩
    · exact ⟨0,fun y hy h => False.elim (by omega)⟩

theorem margen (N : ℕ) : ∃ L : ℕ, ∀ x a b d t : ℕ, 0<x → N ≤ d → L ≤ b →
    t+L ≤ a → collatz^[t] x < N → Acierta x a b d := by
  obtain ⟨L,hL⟩ := limite_finito N
  refine ⟨L,fun x a b d t hx hd hb ht h => ?_⟩
  obtain ⟨m,hm,hl,i,hi,j,hj,he⟩ := hL _ (positivo_c hx t) h
  have hc : m < 2^(19+d) :=
    lt_trans (by omega : m < 19+d) Nat.lt_two_pow_self
  have hv : m ∈ visibles x a b d := by
    refine lectura.mpr ⟨Letras.necesario hm hc,hm.1,i+t,by omega,j,by omega,?_⟩
    rwa [Function.iterate_add_apply]
  unfold Acierta
  rw [coincide hm hv]
  exact ⟨hm,(autorizado hv).2⟩

#print axioms lectura
#print axioms autorizado
#print axioms vacio
#print axioms coincide
#print axioms limite_finito
#print axioms margen
end Lector
