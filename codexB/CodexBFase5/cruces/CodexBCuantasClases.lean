import CodexBColaEntera
import CodexBIdentidad
import Mathlib.Data.Nat.Log

/- Codex B · Una cota finita para toda colección de positivos de
   clases de encuentro distintas. Se cobra cada clase a su mínimo. -/
namespace CodexBCuantasClases
open Salidas (iterar)
open IgualdadIdentitaria (Identicos identicos_symm identicos_trans)
open Finset
open scoped Classical
attribute [local irreducible] Salidas.T iterar

def alto (x : ℕ) := ∀ j, x≤iterar j x
noncomputable def altos (N : ℕ) := (range N).filter alto
def separados (s : Finset ℕ) :=
  (∀ x∈s, 0<x) ∧ (∀ x∈s, ∀ y∈s, Identicos x y → x=y)

variable {D k N M x : ℕ} {s : Finset ℕ}

theorem inicial (h : N≤M) : #(altos N) ≤ #(altos M) :=
  card_le_card (filter_subset_filter _ (range_mono h))

theorem sube (u : 26*k≤D+1) : #(altos (2^(D+1)))*2^k ≤
    #(altos (2^D))*2^k+4*2^D := by
  have b : altos (2^(D+1)) ⊆ altos (2^D) ∪ CodexBColaEntera.altos D 1 (D+1) 0 := by
    intro w h
    obtain ⟨l,a⟩ := mem_filter.mp h
    rcases lt_or_ge w (2^D) with t|t
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_range.mpr t,a⟩))
    apply mem_union.mpr
    right
    rw [CodexBColaEntera.mem,pow_zero,one_mul,add_comm 1]
    exact ⟨mem_range.mp l,t.trans (a _)⟩
  apply (Nat.mul_le_mul_right _ ((card_le_card b).trans (card_union_le _ _))).trans
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (CodexBColaEntera.cola (t:=2*k)
    (by omega) (by omega) (by omega)) _

theorem tramos (h : 26*k≤D)
    (b : #(altos (2^(26*k)))*2^k ≤ 9*2^(26*k)) :
    #(altos (2^D))*2^k ≤ 4*2^D + 5*2^(26*k) := by
  induction D,h using Nat.le_induction with
  | base => omega
  | succ d h ih =>
    apply (sube (by omega : 26*k≤d+1)).trans
    rw [pow_succ]
    omega

theorem bloque (k : ℕ) : #(altos (2^(26*k)))*2^k ≤ 9*2^(26*k) := by
  induction k with
  | zero =>
    have l : #(altos 1)≤1 := by exact (card_filter_le _ _).trans (card_range _).le
    simp
    omega
  | succ k ih =>
    have g := tramos (D:=26*(k+1)) (by omega : 26*k≤26*(k+1)) ih
    rw [Nat.mul_succ,pow_add] at g
    rw [Nat.mul_succ 26 k,pow_add,pow_succ 2 k,←Nat.mul_assoc]
    omega

theorem pocos (h : 2^(26*k)≤N) : #(altos N)*2^k ≤ 13*N := by
  have a : 0<N := lt_of_lt_of_le (by positivity) h
  let d := Nat.log 2 N
  have l : 2^d≤N := Nat.pow_log_le_self 2 a.ne'
  have r : 26*k≤d := (Nat.le_log_iff_pow_le (by decide : 1<2) a.ne').mpr h
  have g : N<2^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
  apply (Nat.mul_le_mul_right _ (inicial g.le)).trans
  apply (tramos (r.trans (Nat.le_succ _)) (bloque k)).trans
  rw [pow_succ]
  omega

theorem menor (l : 0<x) : ∃ w, 0<w ∧ w≤x ∧ Identicos x w ∧ alto w := by
  have a : ∃ y, 0<y ∧ Identicos x y :=
    ⟨x,l,(CodexBIdentidad.shortcut _ _).mpr ⟨0,0,rfl⟩⟩
  obtain ⟨p,h⟩ := Nat.find_spec a
  refine ⟨Nat.find a,p,Nat.find_min' a ⟨l,(CodexBIdentidad.shortcut _ _).mpr ⟨0,0,rfl⟩⟩,h,?_⟩
  intro j
  exact Nat.find_min' a ⟨BasesPadres.positivo _ _ p,
    identicos_trans h ((CodexBIdentidad.shortcut _ _).mpr ⟨j,0,by rw [iterar]⟩)⟩

theorem inyecta (u : separados s) (l : ∀ x∈s, x<N) : #s ≤ #(altos N) := by
  have a (v : s) : ∃ y : altos N, Identicos v.val y.val := by
    obtain ⟨w,_,g,b,d⟩ := menor (u.1 _ v.property)
    exact ⟨⟨w,mem_filter.mpr ⟨mem_range.mpr (g.trans_lt (l _ v.property)),d⟩⟩,b⟩
  choose f h using a
  have e : Function.Injective f := by
    intro v w t
    have p := h v
    rw [t] at p
    exact Subtype.ext (u.2 _ v.property _ w.property (identicos_trans p (identicos_symm (h w))))
  exact card_le_card_of_injective e

theorem cuenta (u : separados s) (l : ∀ x∈s, x<N) (h : 2^(26*k)≤N) : #s*2^k≤13*N :=
  (Nat.mul_le_mul_right _ (inyecta u l)).trans (pocos h)

end CodexBCuantasClases
#print axioms CodexBCuantasClases.pocos
#print axioms CodexBCuantasClases.menor
#print axioms CodexBCuantasClases.inyecta
#print axioms CodexBCuantasClases.cuenta
