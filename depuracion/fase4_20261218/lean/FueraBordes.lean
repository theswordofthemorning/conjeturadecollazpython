import BordesPar

/- Para z menor que el padre 65535 se excluye una sucesión de intervalos
   en toda su órbita. No se supone una verificación externa de Collatz. -/
namespace BordesPar
open Salidas
variable {r n x z : ℕ}

theorem hoja (r : ℕ) (h : r < 65535) (p : 2 ≤ r) : mirar r 135 r = true := by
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
  have e := toma 16 0 tabla (by omega) (by omega)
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

theorem nunca (l : 0<z) (h : z<65535) (j : ℕ) :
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

theorem lejano (h : ℕ) (p : 8≤h) : 429981440+2^h ≤ 65536*3^h := by
  induction h, p using Nat.le_induction with
  | base => decide
  | succ h _ ih =>
    rw [pow_succ,pow_succ]
    omega

theorem fuera (p : evita x = true) (h : ℕ) :
    x + 2^h < 65536*3^h ∨ 65536*3^h ≤ x := by
  simp only [evita,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    Bool.and_eq_false_eq_eq_false_or_eq_false,decide_eq_true_eq,decide_eq_false_iff_not] at p
  by_cases a : 8 ≤ h
  · have b := lejano h a
    left
    omega
  · interval_cases h <;> norm_num <;> omega

theorem exclusion (l : 0<z) (h : z<65535) (j m : ℕ) :
    iterar j z + 2^m < 65536*3^m ∨ 65536*3^m ≤ iterar j z :=
  fuera (nunca l h j) m

theorem lejano16 (h : ℕ) (p : 2≤h) : 387420485+2^h ≤ 43046721*3^h := by
  induction h, p using Nat.le_induction with
  | base => decide
  | succ h _ ih =>
    rw [pow_succ,pow_succ]
    omega

theorem destino16 (l : 0<z) (h : z<65535) (j m : ℕ) :
    iterar j z + 2^m < (iterar 16 65535+1)*3^m ∨ (iterar 16 65535+1)*3^m ≤ iterar j z := by
  have e : iterar 16 65535 + 1 = 43046721 := by decide +kernel
  rw [e]
  have p := nunca l h j
  simp only [evita,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    Bool.and_eq_false_eq_eq_false_or_eq_false,decide_eq_true_eq,decide_eq_false_iff_not] at p
  by_cases a : 2 ≤ m
  · have b := lejano16 m a
    left
    omega
  · interval_cases m <;> norm_num <;> omega

#print axioms destino16
#print axioms nunca
#print axioms exclusion
end BordesPar
