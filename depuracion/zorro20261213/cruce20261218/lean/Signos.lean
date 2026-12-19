import Desde128

/-!
  Un signo por origen. Control del error en progresiones finitas, incluso
  cuando el sitio de decisión queda después del corte de la criba.
-/
namespace Letras
open Finset Salidas PrecioLateral
noncomputable section
open Classical

def voto (x : ℕ) : ℝ := if Elige x 1 then 1 else -1
def saldo (x c N : ℕ) := ∑ i ∈ range N, voto (x+c*i)

theorem magnitud (x : ℕ) : |voto x| = 1 := by
  unfold voto
  split <;> simp

theorem gira {x : ℕ} (h : x%3=1) :
    voto x = if x%2=1 then 1 else -1 := by
  have e : Elige x 1 ↔ x%2=1 := by
    constructor
    · exact fun q => unico (Elige.decide _ h) q
    · intro a
      rw [←a]
      exact Elige.decide _ h
  simp [voto,e]

theorem sigue {x : ℕ} (h : x%3=2) : voto x = voto (T x) := by
  have e : Elige x 1 ↔ Elige (T x) 1 := by
    refine ⟨fun hu => ?_, Elige.sigue _ _ h⟩
    obtain ⟨s,hs⟩ := elige (by unfold T; split <;> omega : T x%3≠0)
    rwa [unico (Elige.sigue _ _ h hs) hu] at hs
  simp [voto,e]

theorem parte (x c N : ℕ) :
    saldo x c N = saldo x (2*c) ((N+1)/2) + saldo (x+c) (2*c) (N/2) := by
  induction N with
  | zero => simp [saldo]
  | succ N ih =>
    have h : saldo x c (N+1) = saldo x c N + voto (x+c*N) := sum_range_succ _ _
    rw [h,ih]
    rcases Nat.mod_two_eq_zero_or_one N with a|a
    · rw [show (N+1)/2=N/2 by omega,show (N+1+1)/2=N/2+1 by omega]
      have e : x+c*N=x+2*c*(N/2) := by
        calc
          _ = x+c*(2*(N/2)) := by congr 2; omega
          _ = _ := by ring
      rw [e]
      unfold saldo
      rw [sum_range_succ]
      ring
    · rw [show (N+1+1)/2=(N+1)/2 by omega,show (N+1)/2=N/2+1 by omega]
      have e : x+c*N=x+c+2*c*(N/2) := by
        have hn : c*N=c*(2*(N/2)+1) := congrArg (c*·) (by omega)
        rw [hn]
        ring
      rw [e]
      unfold saldo
      simp only [sum_range_succ]
      ring

theorem alterna {x c : ℕ} (hx : x%3=1) (hc : c%3=0) (hu : c%2=1) (N : ℕ) :
    |saldo x c N| ≤ 1 := by
  have cancela (i : ℕ) : voto (x+c*i) + voto (x+c*(i+1)) = 0 := by
    have h : (c*i)%3=0 := by rw [Nat.mul_mod,hc]; simp
    rw [Nat.mul_succ,gira (by omega),gira (by omega)]
    split_ifs <;> first | omega | norm_num
  have par (k : ℕ) : saldo x c (2*k) = 0 := by
    induction k with
    | zero => simp [saldo]
    | succ k ih =>
      rw [Nat.mul_succ]
      unfold saldo at *
      rw [sum_range_succ,sum_range_succ,ih,zero_add,cancela]
  rcases Nat.mod_two_eq_zero_or_one N with a|a
  · rw [show N=2*(N/2) by omega,par]
    simp
  · have e : saldo x c N = saldo x c (2*(N/2)) + voto (x+c*(2*(N/2))) := by
      unfold saldo
      exact (congrArg (fun j => ∑ i ∈ range j, voto (x+c*i))
        (show N=2*(N/2)+1 by omega)).trans (sum_range_succ _ _)
    rw [e,par,zero_add,magnitud]

theorem mitad {x c : ℕ} (hx : x%3=2) (hc : c%3=0) (N : ℕ) :
    saldo x (2*c) N = saldo (T x) (if x%2=0 then c else 3*c) N := by
  apply sum_congr rfl
  intro i _
  have g : (2*c*i)%3=0 := by rw [Nat.mul_mod, Nat.mul_mod 2 c,hc]; simp
  rw [sigue (by omega)]
  apply congrArg voto
  rw [Nat.mul_assoc]
  unfold T
  split_ifs <;> (try rw [Nat.mul_assoc 3 c i]) <;> omega

theorem discrepancia {x c N k : ℕ} (hx : x%3≠0) (hc : c%3=0) (hu : c%2=1)
    (hN : N ≤ 2^k) : |saldo x c N| ≤ (k:ℝ)+1 := by
  induction k generalizing x c N with
  | zero =>
    rcases show N=0 ∨ N=1 by simp at hN; omega with rfl|rfl <;> simp [saldo,magnitud]
  | succ k ih =>
    by_cases p : x%3=1
    · exact (alterna p hc hu _).trans (by simp; positivity)
    have h : x%3=2 := by omega
    have a : (x+c)%3=2 := by omega
    rw [pow_succ] at hN
    rw [parte,mitad h hc,mitad a hc]
    apply (abs_add_le _ _).trans
    have g : (3*c)%3=0 := by omega
    have i : (3*c)%2=1 := by omega
    by_cases b : x%2=0
    · have d : (x+c)%2≠0 := by omega
      rw [ite_eq_left b,ite_eq_right d]
      have f : T x%3=1 := by unfold T; split <;> omega
      have e := alterna f hc hu ((N+1)/2)
      have j := ih (x:=T (x+c)) (c:=3*c) (N:=N/2)
        (by unfold T; split <;> omega) g i (by omega)
      push_cast
      linarith
    have d : (x+c)%2=0 := by omega
    rw [ite_eq_right b,ite_eq_left d]
    have f : T (x+c)%3=1 := by unfold T; split <;> omega
    have e := alterna f hc hu (N/2)
    have j := ih (x:=T x) (c:=3*c) (N:=(N+1)/2)
      (by unfold T; split <;> omega) g i (by omega)
    push_cast
    linarith

end

#print axioms gira
#print axioms sigue
#print axioms parte
#print axioms alterna
#print axioms mitad
#print axioms discrepancia
end Letras
