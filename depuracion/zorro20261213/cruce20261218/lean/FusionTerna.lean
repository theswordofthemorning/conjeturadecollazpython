import OrdenTerna

/-!
  Tiempo medio de la primera fusión entre tres partículas con bits justos
  comunes. El coste acumulado cuenta fechas, incluida la fecha cero,
  en que aún hay tres partículas distintas. No se pide fusionar las tres.
-/
namespace TresPistas
open Fuse Fuse.Linear Fuse.Couple Finset
variable {x : ℝ} {p q r : Pt} {n : ℕ}

theorem pago_total (x : ℝ) (p q r : Pt) : 0 ≤ sumap 0.99 x p q r :=
  add_nonneg (add_nonneg (pago_pos (by norm_num) _ _ _) (pago_pos (by norm_num) _ _ _))
    (pago_pos (by norm_num) _ _ _)

theorem costo_empate (he : p.1=q.1 ∨ q.1=r.1) (x : ℝ) :
    (gap p r:ℝ)+1 ≤ (perimetro p q r+1)*sumap 0.99 x p q r := by
  have hu : (gap p r:ℝ) ≤ perimetro p q r := by
    unfold perimetro
    rw [gap_swap r p]
    exact le_add_of_nonneg_left (by positivity)
  refine (add_le_add_left hu _).trans ?_
  apply le_mul_of_one_le_right (by linarith [perimetro_pos p q r])
  unfold sumap
  have h (u v : Pt) : 0 ≤ pago 0.99 x u v := pago_pos (by norm_num) _ _ _
  rcases he with he|he
  · have hg : gap p q=0 := by unfold gap Nat.dist; omega
    linarith only [pago_uno hg 0.99 x,h q r,h r p]
  · have hg : gap q r=0 := by unfold gap Nat.dist; omega
    linarith only [pago_uno hg 0.99 x,h p q,h r p]

theorem hasta (n : ℕ) : Cotado n := by
  induction n with
  | zero =>
    intro p q r x h i _
    have ha : (0:ℝ) ≤ area p q r := by exact_mod_cast area_pos h i
    simp only [balance,acumulada,range_zero,sum_empty]
    linarith only [ha,penal_pos x p q r]
  | succ n ih =>
    intro p q r x h i hv
    by_cases hd : distintas_tres p q r
    · have hs := cota_paso n hv.1 hv.2.1 hv.2.2 hd
      by_cases he : p.1=q.1 ∨ q.1=r.1
      · linarith only [hs,hijo ih h i he hv 0,hijo ih h i he hv 1,
          costo_empate he x,Nat.cast_nonneg (α:=ℝ) (gap p r)]
      have h1 : p.1<q.1 := by omega
      have h2 : q.1<r.1 := by omega
      have hb (b : ℕ) :
          balance n (root x b) (adv b p) (adv b q) (adv b r) ≤
            (area (adv b p) (adv b q) (adv b r):ℝ) :=
        ih (orden h1 b) (orden h2 b) ⟨adv_nn hv.1 b,adv_nn hv.2.1 b,adv_nn hv.2.2 b⟩
      have hu : (area (adv 0 p) (adv 0 q) (adv 0 r):ℝ) +
          area (adv 1 p) (adv 1 q) (adv 1 r) + 8 ≤ 2*(area p q r:ℝ) := by
        exact_mod_cast orden_estricto h1 h2
      have ha := mul_nonneg (add_nonneg (perimetro_pos p q r) zero_le_one) (pago_total x p q r)
      linarith only [hs,hb 0,hb 1,hu,ha]
    have ha : (0:ℝ) ≤ area p q r := by exact_mod_cast area_pos h i
    rw [balance,fusion hd]
    linarith only [ha,penal_pos x p q r]

theorem primera_fusion (hv : correctas x p q r) :
    ∃ K : ℝ, ∀ n : ℕ, (∑ k ∈ range n, costo k p q r) ≤ K := by
  have hb : ∃ K : ℝ, ∀ n, balance n x p q r ≤ K := by
    let P : Pt → Pt → Pt → Prop := fun a b c =>
      correctas x a b c ∧ ∀ n, balance n x p q r = balance n x a b c
    have g : ∀ {a b c}, P a b c → P b c a := by
      intro a b c ht
      exact ⟨⟨ht.1.2.1,ht.1.2.2,ht.1.1⟩,fun n => (ht.2 n).trans (giro ..)⟩
    have s : ∀ {a b c}, P a b c → P b a c := by
      intro a b c ht
      exact ⟨⟨ht.1.2.1,ht.1.1,ht.1.2.2⟩,fun n => (ht.2 n).trans (cambio12 ..)⟩
    obtain ⟨a,b,c,h1,h2,⟨hv',e⟩,_⟩ := ordena (P:=P) g s (p:=p) (q:=q) (r:=r)
      ⟨hv,fun _ => rfl⟩ 0 x
    exact ⟨area a b c,fun n => (e n).trans_le (hasta n h1 h2 hv')⟩
  obtain ⟨K,hK⟩ := hb
  refine ⟨(K+6104*penal x p q r)/4,fun n => ?_⟩
  have h := hK n
  unfold balance acumulada at h
  linarith only [h]

theorem media_finita (p q r : Pt) : Summable (fun k => costo k p q r) := by
  have h : correctas 0 p q r := by simp [correctas,v]
  obtain ⟨K,hK⟩ := primera_fusion h
  refine summable_of_sum_range_le ?_ hK
  intro n
  unfold costo
  exact div_nonneg (sum_nonneg fun i _ => by split <;> norm_num) (by positivity)

#print axioms costo_empate
#print axioms hasta
#print axioms primera_fusion
#print axioms media_finita
end TresPistas
