import BordeUtil
import VentanaUtil

/- Se permite el punto 1033121303, incompatible con un encuentro
   en la racha. El resto se controla hasta la primera caída. -/
namespace BordeUtil
open Salidas Reinicios RelojPar
variable {r n x z : ℕ}

theorem hoja (r : ℕ) (h : r < 524287) (p : 2 ≤ r) : mirar r 173 r = true := by
  have toma (n x : ℕ) (b : bloque n x=true) (l : x≤r) (u : r<x+2^n) :
      caso r = true := by
    induction n generalizing x with
    | zero =>
      have e : r=x := by simp at u; omega
      rwa [e,←bloque]
    | succ n ih =>
      rw [bloque,Bool.and_eq_true] at b
      rw [pow_succ] at u
      by_cases m : r<x+2^n
      · exact ih _ b.1 l m
      · exact ih _ b.2 (by omega) (by omega)
  have e := toma 19 0 tabla (by omega) (by omega)
  simp only [caso,Bool.or_eq_true,decide_eq_true_eq] at e
  exact e.resolve_left (by omega)

theorem tramo (h : mirar r n x = true) (p : 0<x)
    (b : ∀ t, 0<t → t<r → ∀ j, evita (iterar j t)=true) (j : ℕ) :
    evita (iterar j x)=true := by
  induction n generalizing x j with
  | zero =>
    rw [mirar,decide_eq_true_eq] at h
    exact b x p h j
  | succ n ih =>
    rw [mirar,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at h
    rcases h with d|⟨e,g⟩
    · exact b x p d j
    cases j with
    | zero => exact e
    | succ j =>
      exact ih g (show 0<T x by unfold T;split <;> omega) j

theorem nunca (l : 0<z) (h : z<524287) (j : ℕ) :
    evita (iterar j z)=true := by
  induction z using Nat.strong_induction_on generalizing j with
  | h z ih =>
    by_cases p : 2≤z
    · exact tramo (hoja z h p) l (fun t u v => ih t v u (by omega)) j
    · have e (n : ℕ) : iterar n z=1 ∨ iterar n z=2 := by
        induction n with
        | zero => change z=1 ∨ z=2;omega
        | succ n u =>
          rw [sumar]
          rcases u with u|u <;> rw [u] <;> decide
      rcases e j with u|u <;> rw [u] <;> decide

theorem lejano (h : ℕ) (p : 4≤h) : 27894275192+2^h ≤ 3^h*344373768 := by
  induction h, p using Nat.le_induction with
  | base => decide
  | succ h _ ih =>
    rw [pow_succ,pow_succ',mul_assoc]
    omega

theorem exclusion (l : 0<z) (q : z<524287) (i h : ℕ)
    (b : banda h (iterar 16 524287) (iterar i z))
    (u : util 524287 h (iterar i z)) : False := by
  have p := nunca l q i
  unfold banda at b
  unfold util at u
  rw [show iterar 16 524287=344373767 by decide +kernel] at b u
  simp only [evita,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    Bool.and_eq_false_eq_eq_false_or_eq_false,decide_eq_true_eq,decide_eq_false_iff_not] at p
  by_cases a : 4 ≤ h
  · have e := lejano h a
    omega
  · interval_cases h <;> norm_num at b u <;> omega

set_option maxHeartbeats 4000000

theorem toca (h : ℕ) (b : banda h (iterar 16 524287) (iterar n 524287))
    (u : util 524287 h (iterar n 524287)) : n=16 := by
  by_cases a : 56 ≤ n
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le a
    rw [sumar,show iterar 56 524287=364028 by decide +kernel] at b u
    exact (exclusion (by decide : 0<364028) (by decide) i h b u).elim
  have e : h≤3 := by
    by_contra! g
    have v : ∀ i : Fin 56, iterar i.val 524287 < 27894275192 := by decide +kernel
    have l := v ⟨n,by omega⟩
    simp only at l
    have s := lejano h g
    have m := b.1
    rw [show iterar 16 524287=344373767 by decide +kernel] at m
    omega
  have m : ∀ i : Fin 56, ∀ k : Fin 4,
      (3^k.val*344373768 ≤ iterar i.val 524287+2^k.val ∧
      iterar i.val 524287 < 3^k.val*344373768) → i.val=16 := by decide +kernel
  apply m ⟨n,by omega⟩ ⟨h,by omega⟩
  rw [show iterar 16 524287=344373767 by decide +kernel] at b
  exact b

theorem caso_util : protege 524287 := by
  intro z n h p b u
  have d : 524287 ≤ z := by
    by_contra! g
    exact exclusion p g n h b u
  refine ⟨d,?_⟩
  intro m
  rw [show peso 16 524287=16 by decide +kernel,show iterar 16 524287=344373767 by decide +kernel] at m
  have g : z=524287 := by norm_num at m; omega
  subst z
  rw [toca h b u,pow_add,←mul_assoc]
  exact Nat.le_mul_of_pos_right _ (by positivity)

#print axioms nunca
#print axioms exclusion
#print axioms caso_util
end BordeUtil
