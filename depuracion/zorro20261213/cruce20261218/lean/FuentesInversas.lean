import DobleLlegada

/-!
  Adaptaciones de visit_mem en Level/Count/Main/Count y VisitPack.count
  en Level/Count/Tree/Union, de R. Banthia. El destino puede ser un
  impar arbitrario. El receptor puede ser par.
-/
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Narrow NewTree Finset FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section

variable {u x y j k e a d r H K D : ℕ} {v : ℕ → ℕ} {A A' m w q : ℝ}
set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000
variable {F : Finset ℕ} {R C X : ℕ}
variable {T L n i b : ℕ}
open CollatzPosDens Gate Passage Ceiling Five
variable {t N B z U M : ℕ} {S : Finset ℕ}
variable {θ : Prop} {l : BWord} {P : ℝ}

theorem visita {v : BWord} (ho : Odd b) (hu : b≤B) (h : Dispuesto θ B b r e t) (hN : 3 * t ≤ N)
    (hv : BValid (t : ℚ) v) (hl : v.getLast? = some true)
    (hoff : (boff v : ℝ) ≤ 1)
    (hmin : (t : ℝ) < (bwt v : ℝ) * N) (hmax : (bwt v : ℝ) * N ≤ 2.5 * t)
    (hex : 2 * (ones v : ℝ) - v.length ≤ 70499) :
    Meta θ B b N (clockSrc t v) := by
  obtain ⟨ht,htB⟩ := h.minimo (ho.pos.trans_le hu)
  have ht0 : 0 < t := by omega
  have hs := clockSrc_eq ht0 hv
  have hn := odd_of_bsrc ht0 hl hs
  have ha := affine_identity v (t : ℚ)
  rw [hs] at ha
  have he := congrArg (fun a : ℚ => (a : ℝ)) ha
  push_cast at he
  have hw : 0 < (bwt v : ℝ) := by exact_mod_cast bwt_pos v
  have hb : 0 ≤ (boff v : ℝ) := by exact_mod_cast boff_nonneg v
  have htR : (1024 : ℝ) ≤ t := by exact_mod_cast ht
  have lo : N < 3 * clockSrc t v := by
    have : (N : ℝ) < 3 * clockSrc t v := by
      apply (mul_lt_mul_iff_of_pos_left hw).mp
      linarith only [he,hmax,hoff,htR]
    exact_mod_cast this
  have hi : clockSrc t v < N := by
    have : (clockSrc t v : ℝ) < N := by
      apply (mul_lt_mul_iff_of_pos_left hw).mp
      linarith only [he,hmin,hb]
    exact_mod_cast this
  have hid : (clockSrc t v : ℝ) * 3 ^ ones v =
      ((t : ℝ) - (boff v : ℝ)) * 2 ^ v.length := by
    rw [bwt] at he
    push_cast at he
    field_simp at he
    linarith only [he]
  have hlen := clock_length hn.pos (by omega : 2≤t) hoff hid
  have hnt : t ≤ clockSrc t v := by omega
  have acc := (h.duracion (ho.pos.trans_le hu) le_rfl hnt hlen hex).1
  have ord := (h.duracion ho.pos hu hnt hlen hex).2
  have hc := rapidez ho.pos h.camino
  have hh := collatzAccel_iterate_aux v ht0 hl hs
  refine ⟨lo,hi,hn,⟨ones v+r,?_,?_,acc⟩,v.length+ones v+(r+e),Nat.le_floor ?_,?_⟩
  · rw [add_comm,Function.iterate_add_apply,hh,h.camino.oddPart_accel,oddPart_of_odd ho]
  · intro hp i hi
    rcases lt_or_ge i (ones v) with hle|hle
    · exact previas (by omega) hl hv (by exact_mod_cast hoff) hle
    rw [←Nat.sub_add_cancel hle,Function.iterate_add_apply,hh]
    exact h.previos hp _ (by omega)
  · rw [Nat.cast_add]
    exact (add_le_add_right hc _).trans ord
  rw [add_comm,Function.iterate_add_apply,collatz_iterate_of_bsrc ht0 hs,h.camino.ordinary]

theorem fuentes (ho : Odd b) (hu : b≤B) (h : VisitPack N t)
    (ht : Dispuesto θ B b r e t) (hN : 3 * t ≤ N) :
    ∃ U : Finset ℕ, N ≤ 2 ^ 266 * t * U.card ∧ (∀ n∈U, Meta θ B b N n) ∧
      ∀ n ∈ U, ∃ j : ℕ, tmap^[j] n = t := by
  obtain ⟨V,hm,hV⟩ := h
  have ht0 : 0 < t := lt_of_lt_of_le (by decide) (ht.minimo (ho.pos.trans_le hu)).1
  refine ⟨V.image (clockSrc t), ?_, ?_, ?_⟩
  · rw [card_image_of_injOn (inyecta ht0 ht.simple fun v hv => (hV v hv).1)]
    have hb : (3 / 2 ^ (266 : ℕ) : ℝ) * N ≤ (V.card : ℝ) * (2.5 * t) := by
      refine (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg N)).trans ?_
      rw [sum_mul]
      simpa only [sum_const, nsmul_eq_mul] using
        sum_le_sum (s := V) (fun v hv => (hV v hv).2.2.2.2.1)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hb
    have h1 : (N : ℝ) ≤ 2 ^ (266 : ℕ) * t * (V.card : ℝ) := by
      linarith only [hb, Nat.cast_nonneg (α := ℝ) N]
    exact_mod_cast h1
  · intro n hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    obtain ⟨valid,last,off,mn,mx,ex⟩ := hV v hv
    exact visita ho hu ht hN valid last off mn mx ex
  · intro n hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    exact ⟨v.length,tmap_iterate_of_bsrc ht0 (clockSrc_eq ht0 (hV v hv).1)⟩

#print axioms visita
#print axioms fuentes
end
end Ratón.Tronco
