import UltimoRecord

/-!
  Transferencia determinista de un coste subaditivo de segmentos.
  El coste se reinicia en cada trozo. Controlaremos el precio de
  reiniciar el lector en la propia definición del coste.
-/
namespace Baile.Ruta
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power CollatzLocal.Curve Ritmo Auditoria Salidas
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y z h H : ℕ} {ε u v : ℝ} {S : Finset ℕ}

structure Medida where
  valor : ℕ → ℕ → ℝ
  acotada : ∀ x n, valor x n ≤ 2*n
  une : ∀ x a n, valor x (a+n) ≤ valor x a+valor (advance x a) n

namespace Medida
variable {M : Medida}

def Ajuste (M : Medida) (h z : ℕ) := ∀ a n, a+n≤rango z →
  M.valor (advance z a) n ≤ 9*radio h n

def Apto (M : Medida) (h x : ℕ) :=
  ∀ t, Recordar x t → 10000≤advance x t → M.Ajuste h (advance x t)

theorem Apto.sigue (hq : M.Apto h x) (ht : Recordar x t) :
    M.Apto h (advance x t) := by
  intro i hi
  rw [←Slide.add]
  exact hq _ (Record.extend ht hi)

theorem corto (hm : 14≤m) (hg : Despejado m x) (ha : Antes m x j)
    (he : a+n≤j) (hn : rango x<65536*(h+1)) (M : Medida) :
    M.valor (advance x a) n ≤ limite h (rango x) := by
  have ht := tiempo hm hg ha
  have hi : 2*(n:ℝ)≤2000000000*((h:ℝ)+1) := by
    exact_mod_cast (show 2*n≤2000000000*(h+1) by omega)
  exact (M.acotada ..).trans (hi.trans (le_add_of_nonneg_left
    (mul_nonneg (by norm_num) (radio_pos _ _))))

theorem interrumpe (M : Medida) (x a n d : ℕ) (hd : d≤a+n) :
    M.valor (advance x a) n ≤ M.valor (advance x a) (d-a) +
      M.valor (advance (advance x d) (a-d)) (n-(d-a)) := by
  have h1 : n=d-a+(n-(d-a)) := by omega
  have h2 : advance (advance x a) (d-a)=advance (advance x d) (a-d) := by
    rw [←Slide.add,←Slide.add,show a+(d-a)=d+(a-d) by omega]
  exact (congrArg (M.valor (advance x a)) h1).le.trans
    ((M.une ..).trans_eq (by rw [h2]))

theorem grueso (hm : 14≤m) (hf : Limpio h x) (hg : Despejado m x)
    (hq : M.Apto h x) (ha : Antes m x j) (he : a+n≤j) :
    M.valor (advance x a) n ≤ limite h (rango x) := by
  induction j using Nat.strong_induction_on generalizing x a n with
  | h j ih =>
    rcases lt_or_ge (rango x) (65536*(h+1)) with hx|hx
    · exact corto hm hg ha he hx M
    have hz : 10000≤x := by
      have hp : x≠0 := by intro ht;rw [ht] at hx;simp [rango] at hx
      exact (le_trans (by decide : 10000≤2^14)
        ((Nat.pow_le_pow_right (by decide) (by omega : 14≤rango x)).trans
          (Nat.pow_log_le_self 2 hp)))
    have hb : M.Ajuste h x := hq 0 (low_zero _ _ _) hz
    have hc (s : ℕ) (hs : a+s≤rango x) :
        M.valor (advance x a) s≤9*radio h (rango x) := by
      apply (hb a s hs).trans
      unfold radio
      gcongr
      omega
    rcases le_or_gt (a+n) (rango x) with ht|ht
    · exact (hc n ht).trans (local_simple _ _)
    obtain ⟨d,hd,hdn,hr,hu⟩ := contraccion hx (inicial hf hz)
    have hy := hu (le_trans (by decide : 10000≤15000) ((grande hm).trans (ha d (by omega))))
    have hh := ih (j-d) (by omega) (hf.sigue hr) (cola hg hr) (hq.sigue hr)
      (ha.sigue d) (a:=a-d) (n:=n-(d-a)) (by omega)
    refine (M.interrumpe x a n d (by omega)).trans ((add_le_add ?_ hh).trans (resta h hy))
    by_cases hs : a≤d
    · exact hc _ (by omega)
    rw [Nat.sub_eq_zero_of_le (by omega : d≤a)]
    exact (M.acotada _ _).trans (by simpa using radio_pos h (rango x))

end Medida

#print axioms Medida.Apto.sigue
#print axioms Medida.corto
#print axioms Medida.interrumpe
#print axioms Medida.grueso
end
end Baile.Ruta
