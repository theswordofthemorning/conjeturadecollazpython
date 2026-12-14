/- Suma de los ajustes hasta los cruces distintos y separación de varias visitas. -/
import PresupuestoEntrada
import DesfasesAislados

namespace Extensiones
open Salidas TresUnos Finset

theorem disjuntas (l : ℕ → ℕ) (Z : Finset ℕ) :
    (Z:Set ℕ).PairwiseDisjoint (fun z => (range (l z)).image fun i => (z,i)) := by
  intro x _ z _ hx
  rw [Function.onFun,disjoint_left]
  intro p hp hq
  obtain ⟨i,_,hi⟩ := mem_image.mp hp
  obtain ⟨j,_,hj⟩ := mem_image.mp hq
  exact hx (congrArg Prod.fst (hi.trans hj.symm))

theorem repartir (Z : Finset ℕ) (a l : ℕ → ℕ) :
    (∑ p ∈ eventos Z l, (1:ℝ)/sitioEvento a p)=
    ∑ z ∈ Z, ∑ i ∈ range (l z), (1:ℝ)/iterar i (a z) := by
  unfold eventos
  rw [sum_biUnion (disjuntas l Z)]
  apply sum_congr rfl
  intro z _
  rw [sum_image]
  · rfl
  intro i _ j _ he
  exact congrArg Prod.snd he

theorem ajustes_entrada {Y : ℕ} {Z : Finset ℕ} {b l : ℕ → ℕ}
    (h : Entradas Y Z (fun z => U (b z)) l) {m n : ℕ}
    (hm : 2^(100*m)≤Y) (hn : n≤m) :
    (∑ z ∈ Z, logMarca (b z) (l z))*2^(100*m) ≤ 2*cuota m n Z.card := by
  have hs := suma_entradas h hm hn
  rw [repartir] at hs
  apply le_trans _ hs
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro z hz
  have hp : ∀ i, i<l z → 0 < iterar i (U (b z)) :=
    fun i hi => lt_of_lt_of_le (Nat.two_pow_pos _) (hm.trans ((h z hz).2.2 i hi))
  generalize l z=t at hp ⊢
  induction t with
  | zero => simp [ajuste_cero]
  | succ t ih =>
    rw [paso_ajuste,sum_range_succ]
    exact add_le_add (ih (fun i hi => hp i (by omega))) (poco_factor (hp t (by omega)))

def Apartados (Q : ℕ) (e : ℝ) := 0<e ∧ ∀ d : ℕ, 0<d → d<Q →
  ∀ k : ℕ, k≤d → e≤|(d:ℝ)*Real.log 2-(k:ℝ)*Real.log 3|

theorem distancia_fechas {Q : ℕ} {e : ℝ} (hp : Apartados Q e)
    {u v a b : ℕ} (hu : u≠v) (hh : u<v+Q) (hf : v<u+Q)
    (hx : iterar u (U a)=iterar v (U b)) :
    e≤|logMarca a u-logMarca b v| := by
  rcases Nat.lt_or_gt_of_ne hu with h|h
  · have hv := distancia_ajuste (b:=b) (c:=a) (u:=u)
      (hp.2 (v-u) (by omega) (by omega)) (by rwa [show u+(v-u)=v by omega,eq_comm])
    rwa [show u+(v-u)=v by omega,abs_sub_comm] at hv
  have hv := distancia_ajuste (b:=a) (c:=b) (u:=v)
    (hp.2 (u-v) (by omega) (by omega)) (by rwa [show v+(u-v)=u by omega])
  rwa [show v+(u-v)=u by omega] at hv

theorem empaquetar (f : ℕ → ℝ) (S : Finset ℕ) {e : ℝ} (hp : 0<e)
    (hf : ∀ t ∈ S, 0≤f t) (hd : ∀ t ∈ S, ∀ u ∈ S, t≠u → e≤|f t-f u|)
    (M : ℝ) (hm : 0≤M) (hu : ∀ t ∈ S, f t≤M) : S.card*e ≤ e+M := by
  induction S using Finset.strongInductionOn generalizing M with
  | _ S ih =>
    by_cases hh : S.Nonempty
    · obtain ⟨t,ht,hmx⟩ := S.exists_max_image f hh
      rw [←card_erase_add_one ht,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      by_cases hv : (S.erase t).Nonempty
      · have hg (u : ℕ) (hk : u ∈ S.erase t) : f u≤M-e := by
          obtain ⟨hne,hk⟩ := mem_erase.mp hk
          have he := hd u hk t ht hne
          rw [abs_of_nonpos (sub_nonpos.mpr (hmx u hk))] at he
          linarith [hu t ht]
        obtain ⟨j,hj⟩ := hv
        have hm1 := le_trans (hf j (mem_of_mem_erase hj)) (hg j hj)
        have hn := ih (S.erase t) (erase_ssubset ht)
          (fun _ h => hf _ (mem_of_mem_erase h))
          (fun _ h _ g => hd _ (mem_of_mem_erase h) _ (mem_of_mem_erase g)) (M-e) hm1 hg
        linarith
      rw [not_nonempty_iff_eq_empty.mp hv]
      simpa using hm
    rw [not_nonempty_iff_eq_empty.mp hh]
    simp
    linarith

theorem cuenta_fechas {Z : Finset ℕ} {Y Q : ℕ} {e : ℝ} (hp : Apartados Q e)
    (S : ℕ → Finset ℕ) (b : ℕ → ℕ → ℕ)
    (hv : ∀ z ∈ Z, (S z).Nonempty)
    (hh : ∀ z ∈ Z, ∀ t ∈ S z, ∀ u ∈ S z, t<u+Q)
    (he : ∀ z ∈ Z, ∀ t ∈ S z, z<Y ∧ iterar t (U (b z t))=z ∧
      ∀ i, i<t → Y ≤ iterar i (U (b z t)))
    {m n : ℕ} (hm : 2^(100*m)≤Y) (hn : n≤m) :
    ((∑ z ∈ Z, ((S z).card:ℝ))*e-Z.card*e)*2^(100*m) ≤ 2*cuota m n Z.card := by
  classical
  have hmax (z : ℕ) : ∃ t, z ∈ Z → t ∈ S z ∧
      ∀ u ∈ S z, logMarca (b z u) u ≤ logMarca (b z t) t := by
    by_cases hz : z ∈ Z
    · obtain ⟨t,ht,hg⟩ := (S z).exists_max_image (fun u => logMarca (b z u) u) (hv z hz)
      exact ⟨t,fun _ => ⟨ht,hg⟩⟩
    exact ⟨0,fun hg => False.elim (hz hg)⟩
  choose l hl using hmax
  have hd : Entradas Y Z (fun z => U (b z (l z))) l :=
    fun z hz => he z hz _ (hl z hz).1
  have ht := ajustes_entrada hd hm hn
  apply le_trans _ ht
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sub_le_iff_le_add.mpr
  have hg : Z.card*e = ∑ _z ∈ Z, e := by simp
  rw [hg,sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro z hz
  have hs (t : ℕ) : 0≤logMarca (b z t) t := by
    simpa [ajuste_cero] using (ajuste_estricto (b z t)).monotone (Nat.zero_le t)
  rw [add_comm]
  apply empaquetar (fun t => logMarca (b z t) t) (S z) hp.1 (fun t _ => hs t) _ _ (hs _) (hl z hz).2
  intro t ht u hu hne
  exact distancia_fechas hp hne (hh z hz t ht u hu) (hh z hz u hu t ht)
    ((he z hz t ht).2.1.trans (he z hz u hu).2.1.symm)

end Extensiones

#print axioms Extensiones.repartir
#print axioms Extensiones.ajustes_entrada
#print axioms Extensiones.distancia_fechas
#print axioms Extensiones.empaquetar
#print axioms Extensiones.cuenta_fechas
