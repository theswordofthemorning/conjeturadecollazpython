/- Un intervalo de errores ensanchado h posiciones a la izquierda
   cubre tanto sus traslados como los inicios de las ventanas que toca. -/
import DesfaseIntervalos
import PatronIntervalos
namespace Camaleonas.Intervalos
open Salidas Subespacios Finset
variable {n k x h : ℕ} {w : ℕ → ℕ} {J : Finset (ℕ × ℕ)}

def coste (J : Finset (ℕ × ℕ)) : ℕ := ∑ u ∈ J, u.2

def ensanchar (h : ℕ) (u : ℕ × ℕ) : ℕ × ℕ := (u.1-h,u.2+h)

theorem precio_imagen (F : ℕ × ℕ → ℕ × ℕ) (S : Finset (ℕ × ℕ)) :
    coste (S.image F) ≤ ∑ u ∈ S, (F u).2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [coste]
  | @insert a S ha ih =>
    rw [image_insert,sum_insert ha]
    by_cases hu : F a ∈ S.image F
    · rw [insert_eq_of_mem hu]
      omega
    · unfold coste at *
      rw [sum_insert hu]
      exact Nat.add_le_add_left ih _

theorem precio_ensanche (J : Finset (ℕ × ℕ)) (h : ℕ) :
    coste (J.image (ensanchar h)) ≤ coste J+J.card*h := by
  refine (precio_imagen _ _).trans ?_
  simp [ensanchar,sum_add_distrib,coste]

theorem ensanche (hw : ∀ i, w (i+h)=w i) (hc : Variables (Error x w) n J)
    (hn : k+h≤n) :
    Variables (Distinta x (iterar h x)) k (J.image (ensanchar h)) := by
  intro t ht hd
  have hu : Error x w t ∨ Error x w (t+h) := by
    unfold Error
    unfold Distinta at hd
    rw [←sumar,add_comm h] at hd
    rw [hw]
    omega
  rcases hu with hu|hu
  · obtain ⟨u,hi,h1,h2⟩ := hc t (by omega) hu
    refine ⟨ensanchar h u,mem_image_of_mem _ hi,?_⟩
    unfold ensanchar; simp only; omega
  · obtain ⟨u,hi,h1,h2⟩ := hc (t+h) (by omega) hu
    refine ⟨ensanchar h u,mem_image_of_mem _ hi,?_⟩
    unfold ensanchar; simp only; omega

theorem longitud_total {p : ℕ → Prop} (hc : Variables p n J)
    (ha : ∀ t, k≤t → t<n → p t) : n≤k+coste J := by
  let f : ℕ × ℕ → Finset ℕ := fun u => Ico u.1 (u.1+u.2)
  have hv : Ico k n⊆J.biUnion f := by
    intro t ht
    obtain ⟨hl,hh⟩ := mem_Ico.mp ht
    obtain ⟨u,hu,he⟩ := hc t hh (ha t hl hh)
    exact mem_biUnion.mpr ⟨u,hu,mem_Ico.mpr he⟩
  have he := (card_le_card hv).trans card_biUnion_le
  simp [f] at he
  unfold coste
  omega

theorem sin_ventana (hc : Variables (Error x w) n J)
    (ha : ∀ t, k≤t → t+h≤n → ∃ i<h, Error x w (t+i)) :
    n≤k+coste J+J.card*h+h := by
  have hv : Variables (fun t => ∃ i<h, Error x w (t+i)) (n-h) (J.image (ensanchar h)) := by
    intro t ht he
    obtain ⟨i,hi,hh⟩ := he
    obtain ⟨u,hu,h1,h2⟩ := hc (t+i) (by omega) hh
    refine ⟨ensanchar h u,mem_image_of_mem _ hu,?_⟩
    unfold ensanchar; simp only; omega
  have := longitud_total hv (k:=k) (fun t h1 _h2 => ha t h1 (by omega))
  have := precio_ensanche J h
  omega

#print axioms precio_ensanche
#print axioms ensanche
#print axioms sin_ventana
end Camaleonas.Intervalos
