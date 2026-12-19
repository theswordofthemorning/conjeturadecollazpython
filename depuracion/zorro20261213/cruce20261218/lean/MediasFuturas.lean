import CortesFuturos

/-!
  Para una unión de clases de reunión se cuenta sólo en ese
  subconjunto, normalizando por toda la muestra. La etiqueta
  puede depender de la clase, no de la posición dentro de ella.
-/
namespace Futuro
open Finset Filter Topology CollatzLocal CollatzPosDens
open Narrow Narrow.TailDensity Gate Passage Ceiling
open Raices IgualdadIdentitaria Ratón.Tronco
open scoped Classical
noncomputable section
variable {a b c d e i j k m n x y z B D H K M N T : ℕ}
variable {p q ε : ℝ} {F G : ℕ → Prop} {S U : Finset ℕ}
set_option exponentiation.threshold 1000000
open Longitud Power
variable {L : ℕ}
local notation "ℓ" => Ritmo.rango
variable {V : ℕ → ℕ}
open Auditoria

def suma (F : ℕ → Prop) (M a N : ℕ) (V : ℕ → ℕ) :=
  ∑ i ∈ (range N).filter (fun i => F (M*i+a)), observed (M*i+a) (V i)

theorem limite_inferior (datos : Datos) (hf : Estable F)
    (hs : ∀ b∈S, Bottom b ∧ F b ∧ b≤D)
    (hn : Listo D M a N) (V : ℕ → ℕ) :
    N*S.card ≤ 2^424739*suma F M a N V := by
  apply cuenta S _ (fun i => M*i+a) V
  intro b hb
  obtain ⟨h1,hg,h2⟩ := hs _ hb
  have h := hn.mono h2
  have hp := progresion datos h1 h.1 h.2
  rw [precio,←Nat.mul_assoc 2,←pow_succ'] at hp
  refine hp.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  have hv := identicos_symm (mismo (M*i+a))
  rw [he] at hv
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hf _ _ (identicos.mp hv) hg⟩,he⟩

theorem dominio (hf : Estable F) (h : ∀ b, Bottom b → F b → b≤D) (y : ℕ)
    (hy : F y) : minimo y≤D := by
  rcases Nat.eq_zero_or_pos y with h0|h0
  · exact (partida y).trans (h0.trans_le (Nat.zero_le _))
  obtain ⟨c,_,hc,i,hi⟩ := orbit_point h0
  exact ((baja y i).trans_eq hi).trans (h c hc
    (hf y c ⟨i,0,hi⟩ hy))

theorem limite_superior (hf : Estable F) (h : ∀ b, Bottom b → F b → b≤D) (M a N : ℕ) :
    ∃ T, suma F M a N (fun _ => T) ≤ D*N := by
  let S := (range N).filter (fun i => F (M*i+a))
  choose t ht using fecha
  let T := S.sup (fun i => t (M*i+a))
  refine ⟨T,?_⟩
  calc
    _ ≤ ∑ _i∈S,D := by
      apply sum_le_sum
      intro i hi
      have hv : t (M*i+a)≤T := le_sup (f:=fun j => t (M*j+a)) hi
      exact ((observed_le hv _).trans_eq (ht _)).trans (dominio hf h _ (mem_filter.mp hi).2)
    _ ≤ D*N := by
      rw [sum_const,smul_eq_mul,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ ((card_filter_le _ _).trans_eq (card_range _))

theorem incontables (h : ¬∃ D, ∀ b, Bottom b → F b → b≤D) (k : ℕ) :
    ∃ D : ℕ, ∃ S : Finset ℕ, S.card=k ∧ ∀ b∈S, Bottom b ∧ F b ∧ b≤D := by
  push Not at h
  induction k with
  | zero => exact ⟨0,∅,by simp⟩
  | succ k ih =>
    obtain ⟨D,S,hS,hc⟩ := ih
    obtain ⟨a,ha,hf,hh⟩ := h D
    have hn : a∉S := fun hs => hh.not_ge (hc _ hs).2.2
    refine ⟨a,insert a S,by rw [card_insert_of_notMem hn,hS],?_⟩
    intro b hb
    rcases mem_insert.mp hb with rfl|h'
    · exact ⟨ha,hf,le_rfl⟩
    exact ⟨(hc b h').1,(hc b h').2.1,(hc b h').2.2.trans hh.le⟩

#print axioms limite_inferior
#print axioms dominio
#print axioms limite_superior
#print axioms incontables
end
end Futuro
