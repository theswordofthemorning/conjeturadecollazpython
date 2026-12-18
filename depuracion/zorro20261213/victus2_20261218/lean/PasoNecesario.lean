import Visita
import Divergencia

/-! Una prueba de reunión con excepciones de peso armónico finito
debe atravesar cada paso de unidad a > 8, en una subserie divergente.
La fila es q ≡ 19 mod 24. No se impone un tope al reloj de ninguno de los lados. -/
namespace Auditoria.Paso
open CollatzLocal CollatzPosDens.Level.FixedTime Filter Topology Finset
open scoped Classical
noncomputable section
variable {a b n x y : ℕ} {B : ℕ → Prop}

theorem densidades (ha : 8 < a) (hu : ¬3 ∣ a) :
    ∃ p : ℝ, Ceiling.CommonDensity (Pasa a) p ∧ 0 < p ∧ p < 1 := by
  obtain ⟨p,_,hp⟩ := Narrow.cutoff_density (M := a+1) (F := Pasa a)
    fun x hx => paso_T (by omega)
  have h : Ceiling.CommonDensity (Pasa a) p := hp
  obtain ⟨r,hr,hr'⟩ := receptor_directo (by omega : 0 < a)
  have pos : 0 < p := by
    apply (hr'.mpr hu).trans_le (monotonia hr h ?_)
    rintro k ⟨i,he,ht⟩
    exact (llegada he ht).mpr ⟨0,rfl⟩
  obtain ⟨b,hb,hi,h3,hn⟩ := testigo ha
  obtain ⟨s,hs,hs',_⟩ := Descent.first_landing a b hb
  let Llegan := fun z : ℕ => ∃ i : ℕ, collatz^[i] z=b ∧ ∀ j < i, a < collatz^[j] z
  have hj : Ceiling.CommonDensity Llegan s := hs
  refine ⟨p,h,pos,sub_pos.mp ((hs'.mpr ⟨hi,h3⟩).trans_le (monotonia hj (negativa h) ?_))⟩
  rintro k ⟨i,he,ht⟩ hk
  exact hn ((llegada he ht).mp hk)

theorem peso_infinito (ha : 8 < a) (hu : ¬3 ∣ a) :
    ¬ Summable (costeQ (borde (Pasa a))) := by
  obtain ⟨_,hp,h1,h2⟩ := densidades ha hu
  exact Flexibles.diverge (Flexibles.eventual (M:=a+1) fun _ h => paso_T (by omega))
    h1 h2 (limite_impares hp)

def SinPaso (a x y : ℕ) := ∃ i j : ℕ, tmap^[i] x=tmap^[j] y ∧
    (∀ k < i, tmap^[k] x ≠ a) ∧ (∀ k < j, tmap^[k] y ≠ a)

lemma conserva (h : SinPaso a x y) : Pasa a x ↔ Pasa a y := by
  obtain ⟨i,j,e,hi,hj⟩ := h
  rw [← paso_repetido hi,← paso_repetido hj,e]

theorem sin_paso_iff : SinPaso a x y ↔ SeUnen tmap x y ∧ (Pasa a x ↔ Pasa a y) := by
  constructor
  · intro h
    refine ⟨?_,conserva h⟩
    obtain ⟨i,j,e,_⟩ := h
    exact ⟨i,j,e⟩
  · rintro ⟨⟨i,j,e⟩,h⟩
    by_cases u : Pasa a x
    · have v := h.mp u
      unfold Pasa at u v
      exact ⟨Nat.find u,Nat.find v,(Nat.find_spec u).trans (Nat.find_spec v).symm,
        fun _ hk => Nat.find_min u hk,fun _ hk => Nat.find_min v hk⟩
    · exact ⟨i,j,e,fun k _ eq => u ⟨k,eq⟩,fun k _ eq => u (h.mpr ⟨k,eq⟩)⟩

theorem concatena {z : ℕ} (h : SinPaso a x y) (k : SinPaso a y z) :
    SinPaso a x z := by
  rw [sin_paso_iff] at h k ⊢
  exact ⟨h.1.transita k.1,h.2.trans k.2⟩

def Obliga (a q : ℕ) := q%24=19 ∧ ¬ SinPaso a (4*q-2) (4*q-1)

theorem obligacion (ha : 8 < a) (hu : ¬3 ∣ a) :
    ¬ Summable (costeQ (Obliga a)) := by
  intro hs
  apply peso_infinito ha hu
  exact suma_subconjunto (fun _ h => ⟨h.1,fun e => h.2 (conserva e)⟩) hs

theorem ineludible (ha : 8 < a) (hu : ¬3 ∣ a)
    (h : ∀ q, q%24=19 → ¬ B q → SinPaso a (4*q-2) (4*q-1)) :
    ¬ Summable (costeQ B) := by
  intro hs
  apply obligacion ha hu
  refine suma_subconjunto ?_ hs
  intro q e
  by_contra hb
  exact e.2 (h _ e.1 hb)

theorem todos_los_padres {m : ℕ} (hm : 8 < m) (hi : m%2=1) :
    ¬ Summable (costeQ (Obliga (blanco m))) := by
  apply obligacion _ (valida hi).2.1
  unfold blanco tmap
  split_ifs <;> omega

theorem piloto (t : ℕ) : ¬ Summable (costeQ (Obliga (212383+589824*t))) :=
  obligacion (by omega) (by omega)

#print axioms densidades
#print axioms peso_infinito
#print axioms sin_paso_iff
#print axioms concatena
#print axioms ineludible
#print axioms todos_los_padres
#print axioms piloto
end
end Auditoria.Paso
