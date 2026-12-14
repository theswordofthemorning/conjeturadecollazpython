/- Una porción de la segunda copia puede estar pagada por la primera,
   pero las dos pertenecen a la misma pieza. -/
import AlturaSolape
namespace Camaleonas.Repeticiones
open Salidas Huecos Finset
variable {x n b d K r u : ℕ} {p : Parte} {S : Finset Parte}

noncomputable def solape (b : ℕ) (p : Parte) :=
  masa (b+(p.a+p.h)) (p.l-p.h)

theorem descontar (hb : 0<b) (hd : 0<d) (r : ℕ) :
    (1-1/(d:ℝ))*masa b r ≤ masa b (r-r/d) := by
  have ht := ultimo hb d r
  have hu : masa (b+(r-r/d)) (r/d)≤masa b r/d :=
    (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  have hs := suma_partir b (r-r/d) (r/d) (fun _ => 1)
  rw [Nat.sub_add_cancel (Nat.div_le_self _ _)] at hs
  change masa b r=masa b (r-r/d)+masa (b+(r-r/d)) (r/d) at hs
  rw [sub_mul,one_mul,one_div,←div_eq_inv_mul]
  linarith

theorem solape_largo (hp : Palabra x n p) (hs : SinRetorno x p) (hb : 0<b)
    (hd : 0<d) (hg : b+(p.a+p.h)<K*(p.l-p.h)) :
    (1-1/(d:ℝ))*solape b p≤
      ∑ t ∈ Ico p.a (p.a+p.l), alta x b (d*(K+1)) t/((b:ℝ)+t) := by
  have ht : p.h<p.l := by
    by_contra! he
    rw [Nat.sub_eq_zero_of_le he,mul_zero] at hg
    omega
  obtain ⟨u,hu,hv⟩ := inicio_grande hp hs ht
  have hi : u≤p.a+p.h := by omega
  let r := p.l-p.h
  have hl : Ico u (u+(r-r/d)) ⊆ Ico p.a (p.a+p.l) := by
    intro t h
    obtain ⟨h1,h2⟩ := mem_Ico.mp h
    have hh := Nat.sub_le r (r/d)
    apply mem_Ico.mpr
    unfold r at *
    omega
  refine (descontar (by omega : 0<b+(p.a+p.h)) hd r).trans
    ((desplazar hb hi _).trans ?_)
  rw [←intervalo]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hl (f:=fun t =>
    alta x b (d*(K+1)) t/((b:ℝ)+t)) (by intros; unfold alta; split <;> positivity))
  apply sum_le_sum
  intro t hh
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (mem_Ico.mp hh).1
  have hj := Nat.lt_of_add_lt_add_left (mem_Ico.mp hh).2
  rw [alta,if_pos (altura_solape hd hj ((Nat.add_le_add_left hi b).trans_lt hg) hv)]

theorem local_solape (hp : Palabra x n p) (hs : SinRetorno x p) (hb : 0<b)
    (hd : 0<d) (hk : 0<K) :
    (1-1/(d:ℝ))*solape b p ≤ 1/(K:ℝ)+
      ∑ t ∈ Ico p.a (p.a+p.l), alta x b (d*(K+1)) t/((b:ℝ)+t) := by
  by_cases hg : b+(p.a+p.h)<K*(p.l-p.h)
  · exact (solape_largo hp hs hb hd hg).trans (le_add_of_nonneg_left (by positivity))
  have hv : solape b p ≤ 1/(K:ℝ) := by
    have hu := resto (b:=b) (K:=K) (⟨p.a+p.h,p.l-p.h,p.l-p.h⟩ : Parte)
      le_rfl hb hk (by simp only; omega)
    simp only [Nat.add_sub_cancel] at hu
    exact hu
  have ha : (1-1/(d:ℝ))≤1 := by simp
  refine ((mul_le_of_le_one_left (show 0≤solape b p from masa_pos _ _) ha).trans hv).trans
    (le_add_of_nonneg_right ?_)
  apply sum_nonneg; intros; unfold alta; split <;> positivity

theorem ahorro (hl : Lectura x n S) (ha : Abierta x S) (hb : 0<b) (hd : 0<d) (hk : 0<K) :
    (1-1/(d:ℝ))*(∑ p ∈ S, solape b p) ≤ (S.card:ℝ)/K+suma b n (alta x b (d*(K+1))) := by
  unfold suma
  rw [descomponer hl,mul_sum,show (S.card:ℝ)/K=∑ _p ∈ S, 1/(K:ℝ) by simp [div_eq_mul_inv],
    ←sum_add_distrib]
  exact sum_le_sum (fun p h => local_solape (hl.palabras p h) (ha p h) hb hd hk)

#check ahorro
#print axioms descontar
#print axioms solape_largo
#print axioms local_solape
#print axioms ahorro
end Camaleonas.Repeticiones
