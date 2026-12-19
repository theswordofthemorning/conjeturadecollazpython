import TablaCapas

/-!
  Una pérdida al bajar por el árbol binario sólo puede deberse a la
  última capa o a una ampliación en una octava de coste sumable.
-/
namespace CapasAltas
open Finset Filter Topology CollatzLocal CollatzLocal.Descent CollatzLocal.Narrow.TailDensity
open Auditoria Auditoria.Arbol Fuse Fuse.Linear TresPistas
open scoped Classical
noncomputable section
variable {m u h k n a b j D x : ℕ} {F : ℕ → Prop} {p q : Pt} {s : SetP} {δ : ℝ}
local notation "ℓ" => Ritmo.rango
variable {L : ℕ}
variable (R : Tabla)

def rompe (F : ℕ → Prop) (u : ℕ) :=
  vale R F u ∧ ∃ j, sale (altura R u) (largo R u) j ∧ ¬F (lift (punta (altura R u) j) u)

theorem hijo (hu : 0<u) (hb : b<2) : ℓ (b+2*u) = ℓ u+1 := by
  obtain ⟨hl,hr⟩ := rank_bounds hu (show Nat.log 2 u = ℓ u from rfl)
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    apply Nat.log_lt_of_lt_pow (by omega)
    rw [Nat.succ_eq_add_one,pow_succ' 2 (ℓ u+1)]
    omega
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_succ']
  omega

theorem escala_sucesora (hk : 0<k) : Listas.escala (k+1) ≤ Listas.escala k+1 := by
  have he : Nat.log 2 (k+1) ≤ Nat.log 2 k+1 := by
    apply Nat.le_of_lt_succ
    refine Nat.log_lt_of_lt_pow (by omega) ?_
    rw [Nat.succ_eq_add_one,pow_succ' 2 (Nat.log 2 k+1)]
    have ht := Nat.lt_pow_succ_log_self (by decide : 1<2) k
    rw [Nat.succ_eq_add_one] at ht
    omega
  unfold Listas.escala
  omega

theorem crece_fase : Tendsto fase atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [(RelojesLibres.crece.comp RelojesLibres.crece).eventually
    (eventually_ge_atTop (10000*n))] with u hu
  change 10000*n≤Nat.log 2 (ℓ u) at hu
  unfold fase Listas.escala
  omega

theorem hijo_doble (hu : 0<u) (hb : b<2) (hk : 0<ℓ u) :
    Escalas.lista (b+2*u) ⊆ paleta (ℓ u) := by
  intro p hp
  have hi : Listas.tam (ℓ (b+2*u)) ≤ ancho (ℓ u) := by
    rw [hijo hu hb,Listas.tam,ancho,Listas.tam,←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (escala_sucesora hk)
  have he := Listas.miembro.mp hp
  exact Listas.miembro.mpr ⟨he.1.trans hi,he.2.trans_le (Nat.pow_le_pow_right (by decide) hi)⟩

theorem detecta (hf : After m F) (hu : 0<u) (hm : m≤u) (hb : b<2) (hk : 2≤ℓ u)
    (hr : 0<fase u) (hv : vale R F u) (hn : ¬vale R F (b+2*u)) :
    rompe R F u ∨ sube F u := by
  by_cases e : fase u = fase (b+2*u)
  · left
    refine ⟨hv,ultima hf hm hb hv ?_⟩
    unfold vale bloque altura largo at hn
    rwa [←e] at hn
  right
  have hi : Listas.escala (ℓ u) ≠ Listas.escala (ℓ u+1) := by
    unfold fase at e
    rwa [hijo hu hb] at e
  refine ⟨hk,hi,?_⟩
  have hj : 0 < fase (b+2*u) := by
    apply lt_of_lt_of_le hr
    rw [fase,fase,hijo hu hb]
    exact Nat.div_le_div_right (Nat.log_mono_right (Nat.le_succ _))
  unfold vale at hn
  push Not at hn
  obtain ⟨p,hp,he⟩ := hn
  have ha : adv b p ∈ Escalas.lista (b+2*u) := by
    rcases imagen hp hb with h|⟨t,ht,eq⟩
    · exact quedan R h
    rw [eq];exact entran R hj ht
  refine ⟨_,hijo_doble hu hb (by omega) ha,fun e => he ?_⟩
  exact (hf _ ((by omega : m≤b+2*u).trans (Franja.alza p _))).mp
    (by rw [pasa p hb];exact e.mp (inicial R _ hv))

theorem divergencia (hf : After m F) (hp : Ceiling.CommonDensity F δ)
    (h1 : 0<δ) (h2 : δ<1) : ¬Summable (costeQ (rompe R F)) := by
  intro hs
  apply Franja.perdida h1 h2 (conserva R hf hp)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (((crece_fase.eventually (eventually_gt_atTop 0)).and
    (RelojesLibres.crece.eventually (eventually_ge_atTop 2))).and
    (eventually_ge_atTop (m+1)))
  have ht := Fibras.serie_union hs (saltos hf)
  refine suma_subconjunto ?_ (Fibras.serie_union (Franja.finito (2*N))
    (TresPistas.finita (range 2) (Franja.serie_imagen ht)))
  intro i hi
  by_cases hl : i < 2*N
  · exact .inl hl
  obtain ⟨⟨hr,hk⟩,hu⟩ := hN (i/2) (by omega)
  have hb : i%2<2 := by omega
  refine .inr ⟨i%2,mem_range.mpr hb,i/2,by omega,?_,by omega⟩
  exact detecta R hf (by omega) (by omega) hb hk hr hi.1 (by rw [Nat.mod_add_div];exact hi.2)

end
#print axioms hijo
#print axioms escala_sucesora
#print axioms crece_fase
#print axioms detecta
#print axioms divergencia
end CapasAltas
