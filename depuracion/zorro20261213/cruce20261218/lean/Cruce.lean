import Censo
import Cotas
import Masas

/-!
  Ratón y Leonas. Transferencia del mapa de visitas a las clases de reunión.
  En Junta se exigen tanto la pertenencia a la lista como la minimalidad global.
  La pertenencia es finita. La minimalidad no se decide con la criba.
-/
namespace Raices
open Finset Filter Topology CollatzLocal CollatzLocal.Descent
open IgualdadIdentitaria Auditoria
open scoped Classical

theorem reloj (n i : ℕ) : camino i n = collatz^[i] n := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [camino,ih,Function.iterate_succ_apply']
    rfl

theorem identicos {x y : ℕ} : Identicos x y ↔ SeUnen collatz x y := by
  simp only [Identicos,SeUnen,reloj]

theorem sin_menor {x : ℕ} (hx : 0 < x) : Minimo x ↔ ¬ Menor x := by
  constructor
  · rintro h ⟨m,hm,hl,e⟩
    exact (h.2 m hm (identicos.mpr e)).not_gt hl
  · intro h
    exact ⟨hx, fun y hy e => le_of_not_gt fun hl => h ⟨y,hy,hl,identicos.mp e⟩⟩

def Junta (n x : ℕ) := ∃ m ∈ lista n, Minimo m ∧ m < 2^(19+n) ∧ Identicos x m

theorem estable (n : ℕ) : Estable (Junta n) := by
  rintro x y h ⟨m,hm,hl,hu,he⟩
  exact ⟨m,hm,hl,hu,identicos_trans (identicos.mpr h.simetria) he⟩

theorem equivale (n x : ℕ) :
    Junta n x ↔ ∃ y, 0 < y ∧ y < 2^(19+n) ∧ Identicos x y := by
  constructor
  · rintro ⟨m,_,hm,hl,he⟩
    exact ⟨m,hm.1,hl,he⟩
  · rintro ⟨y,hy,hu,he⟩
    obtain ⟨m,hc,hm,hmy,hly⟩ := reducir hy hu
    exact ⟨m,hc,hm,hly.trans_lt hu,identicos_trans he hmy⟩

theorem masa {n : ℕ} {v : ℝ} (h : Record.Fraction (19+n) v) :
    ∃ q, v < q ∧ Ceiling.CommonDensity (Junta n) q := by
  obtain ⟨p,hp,hf⟩ := h
  obtain ⟨q,_,hq⟩ := Narrow.cutoff_density (M:=0) (F:=Junta n)
    (fun x _ => ⟨estable n _ _ (un_paso x).simetria,estable n _ _ (un_paso x)⟩)
  refine ⟨q,hp.trans_le ?_,hq⟩
  refine le_of_tendsto_of_tendsto' (hf 1 0 (by decide)) (hq 1 0 (by decide)) ?_
  intro N
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨e,t,hl,hu⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨e,(equivale n _).mpr ⟨_,hl,hu,identicos.mpr ⟨t,0,rfl⟩⟩⟩

def Prueba (n : ℕ) : Prop :=
  ∀ m ∈ lista n, 1 < m → m < 2^(19+n) → Menor m

theorem exacta (n : ℕ) : Prueba n ↔ ∀ x, Junta n x → LlegaA1 x := by
  constructor
  · rintro h x ⟨m,hc,hm,hl,he⟩
    apply (llega_a_1_iff x).mpr
    rcases eq_or_lt_of_le (show 1 ≤ m from hm.1) with e|h'
    · rwa [e]
    · exact ((sin_menor hm.1).mp hm (h _ hc h' hl)).elim
  · intro h m hc hm hl
    by_contra hn
    have hmin := (sin_menor (by omega : 0 < m)).mpr hn
    exact (hmin.2 1 (by decide) ((llega_a_1_iff m).mp
      (h m ⟨m,hc,hmin,hl,identicos_refl m⟩))).not_gt hm

theorem alcance {n : ℕ} {v : ℝ} (h : Record.Fraction (19+n) v) (hp : Prueba n) :
    ∃ p, v < p ∧ Ceiling.CommonDensity LlegaA1 p := by
  obtain ⟨q,hq,hd⟩ := masa h
  have hs : Estable LlegaA1 :=
    fun _ _ he hx => (mismo_destino (identicos.mpr he)).mp hx
  obtain ⟨p,_,hu⟩ := Narrow.cutoff_density (M:=0) (F:=LlegaA1)
    (fun x _ => ⟨hs _ _ (un_paso x).simetria,hs _ _ (un_paso x)⟩)
  exact ⟨p,hq.trans_le (monotonia hd hu ((exacta n).mp hp)),hu⟩

set_option maxRecDepth 6000 in
theorem familias559 : #(lista 540) < 2^520 ∧
    ∃ p, 999023020 / 1000000000 < p ∧ Ceiling.CommonDensity (Junta 540) p :=
  ⟨(tope _).trans_lt (by decide +kernel), masa (n:=540) Tramos.visita559⟩

theorem familias565 : #(lista 546) < 2^526 ∧
    ∃ p, 999158130 / 1000000000 < p ∧ Ceiling.CommonDensity (Junta 546) p :=
  ⟨limite565, masa (n:=546) Tramos.visita565⟩

theorem familias640 : #(lista 621) < 2^597 ∧
    ∃ p, 999681670 / 1000000000 < p ∧ Ceiling.CommonDensity (Junta 621) p :=
  ⟨limite640, masa (n:=621) Tramos.visita640⟩

#print axioms identicos
#print axioms equivale
#print axioms masa
#print axioms exacta
#print axioms alcance
#print axioms familias559
#print axioms familias565
#print axioms familias640
end Raices
