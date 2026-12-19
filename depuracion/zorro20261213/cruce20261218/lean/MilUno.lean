import Intercambio

/-!
  Para cualquier terna fija de partículas, la probabilidad de que las
  tres sigan distintas es O((1+n)^(-1001/1000)).
-/
namespace Listas
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open scoped Classical
noncomputable section
variable {p q r : Pt} {x t : ℝ} {k n : ℕ}

theorem nulo (h : ¬distintas_tres p q r) (n : ℕ) : costo n p q r=0 := by
  have he := fusion (n:=n+1) h
  rw [acumulada,sum_range_succ,←show acumulada n p q r =
    ∑ i ∈ range n, costo i p q r from rfl,fusion h,zero_add] at he
  exact he

theorem costo_pos (n : ℕ) (p q r : Pt) : 0 ≤ costo n p q r := by
  unfold costo
  exact div_nonneg (sum_nonneg fun i _ => by split <;> norm_num) (by positivity)

theorem cero (p q r : Pt) : costo 0 p q r ≤ 1 := by
  by_cases hd : distintas_tres p q r
  · simp [costo,walk,hd.1,hd.2.1,hd.2.2]
  rw [nulo hd]
  exact zero_le_one

theorem cuota_pos (k : ℕ) (p q r : Pt) : 0 ≤ cuota k p q r :=
  div_nonneg (mul_nonneg (by norm_num) (Fpos p q r)) (by positivity)

theorem principal (n : ℕ) : Cota n := by
  induction n with
  | zero =>
    intro p q r x k h i _ _
    have h1 := peso_pos k
    have ha : 0 ≤ (area p q r:ℝ) := by exact_mod_cast area_pos h i
    have hh := add_nonneg (precio_pos x p q r) (cuota_pos k p q r)
    have h2 := mul_le_of_le_one_right (by positivity : 0≤(k:ℝ)*peso k) (cero p q r)
    rw [cuenta,Nat.add_zero,Nat.cast_zero,add_zero]
    linarith only [h2,mul_nonneg h1.le hh,mul_nonneg h1.le ha]
  | succ n ih =>
    intro p q r x k h i hv hk
    by_cases hd : distintas_tres p q r
    · have h1 := conjunto hk (deuda_pos x p q r) (tope_total h i x)
      have h2 := desciende ih hk h i hv hd
      rw [crece k] at h2
      unfold cuenta
      linarith only [h2,mul_le_mul_of_nonneg_left h1 (peso_pos k).le]
    rw [cuenta,nulo hd,mul_zero]
    have ha : 0 ≤ (area p q r:ℝ) := by exact_mod_cast area_pos h i
    have h1 := peso_pos k
    have h2 := precio_pos x p q r
    have h3 := cuota_pos k p q r
    exact le_trans (sub_nonpos.mpr (by positivity)) (by positivity)

theorem cola (h : p.1≤q.1) (i : q.1≤r.1) (hc : correctas x p q r) (hk : K≤k) (n : ℕ) :
    ((k:ℝ)+n)*peso (k+n)*costo n p q r ≤
      peso k*((k:ℝ)+(area p q r:ℝ)+precio x p q r+cuota k p q r) := by
  have he := principal n h i hc hk
  unfold cuenta at he
  linarith only [he]

theorem potencia_mil {a : ℝ} (_ha : 0 ≤ a) (h : a^1000 ≤ k+(n:ℝ)) :
    a ≤ peso (k+n) := by
  apply le_of_pow_le_pow_left₀ (n:=1000) (by decide) (peso_pos _).le
  exact h.trans (by simpa only [Nat.cast_add] using potencia (k+n))

theorem orden_costo {s : Finset Pt} (hp : p ∈ s) (hq : q ∈ s) (hr : r ∈ s) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a.1 ≤ b.1 ∧ b.1 ≤ c.1 ∧
      ∀ n, costo n p q r = costo n a b c := by
  let P := fun a b c => a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ ∀ n, costo n p q r=costo n a b c
  have hg : ∀ {a b c}, P a b c → P b c a := by
    rintro a b c ⟨h1,h2,h3,h⟩
    refine ⟨h2,h3,h1,fun n => (h n).trans ?_⟩
    unfold costo
    congr 1
    apply sum_congr rfl
    intro i _
    congr 1
    exact propext and_rotate
  have hs : ∀ {a b c}, P a b c → P b a c := by
    rintro a b c ⟨h1,h2,h3,h⟩
    refine ⟨h2,h1,h3,fun n => (h n).trans ?_⟩
    unfold costo
    congr 1
    apply sum_congr rfl
    intro i _
    congr 1
    apply propext
    constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨a.symm,c.symm,b.symm⟩
  obtain ⟨a,b,c,h1,h2,⟨u,v,w,hh⟩,_⟩ := ordena (P:=P) hg hs (p:=p) (q:=q) (r:=r)
    ⟨hp,hq,hr,fun _ => rfl⟩ 0 0
  exact ⟨a,u,b,v,c,w,h1,h2,hh⟩

theorem exponente (p q r : Pt) :
    ∃ A : ℝ, ∀ n : ℕ, ∀ a : ℝ, 0 ≤ a → a^1000 ≤ (1:ℝ)+n →
      (1+(n:ℝ))*a*costo n p q r ≤ A := by
  obtain ⟨k,hk⟩ := exists_nat_gt K
  have hu := (show (1:ℝ) ≤ 100 by norm_num).trans (K_grande.trans hk.le)
  obtain ⟨a,_,b,_,c,_,h1,h2,hh⟩ := orden_costo (s:={p,q,r})
    (show p ∈ _ by simp) (show q ∈ _ by simp) (show r ∈ _ by simp)
  have hv : correctas 0 a b c := by simp [correctas,v]
  refine ⟨peso k*((k:ℝ)+(area a b c:ℝ)+precio 0 a b c+cuota k a b c),
    fun n d hd hn => ?_⟩
  rw [hh]
  have hw : (1:ℝ)+n ≤ k+(n:ℝ) := by linarith
  have ht := potencia_mil hd (hn.trans hw)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hw ht hd (by positivity))
    (costo_pos n a b c)).trans (cola h1 h2 hv hk.le n)

end
#print axioms principal
#print axioms cola
#print axioms potencia_mil
#print axioms orden_costo
#print axioms exponente
end Listas
