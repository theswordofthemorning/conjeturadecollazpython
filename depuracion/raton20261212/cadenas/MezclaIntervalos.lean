/- Se permiten cambios de fantasma y de fase sin fijar un itinerario.
   Se leen n+33 entradas para obtener n ventanas completas de longitud 34. -/
import QuinceFases
namespace Camaleonas.Intervalos
open Salidas Subespacios Finset
variable {n x b : ℕ} {J : Finset (ℕ × ℕ)}

def Marcas (x n : ℕ) (J : Finset (ℕ × ℕ)) : Prop :=
  ∀ t, t<n → ¬Copia34 x t → ∃ i≤33, ∃ u ∈ J, u.1≤t+i ∧ t+i<u.1+u.2

theorem locales (hs : ConcentracionPesos) (r : ℕ) :
    ∃ A : ℕ, ∀ {n x b : ℕ} {J : Finset (ℕ × ℕ)}, 0<x → x<2^b →
      J.card≤r → Marcas x n J → n≤33*(coste J+33*r)+A*(b+33) := by
  obtain ⟨A,hA⟩ := area_local hs r
  refine ⟨A,?_⟩
  intro n x b J hx hb hr hm
  have hc : Variables (Malo x 33) n (J.image (ensanchar 33)) := by
    intro t ht hd
    obtain ⟨i,hi,u,hu,h1,h2⟩ := hm t ht (fun h => obstaculo34 hx h hd)
    refine ⟨ensanchar 33 u,mem_image_of_mem _ hu,?_⟩
    unfold ensanchar; simp only; omega
  have := hA hx hb (card_image_le.trans hr) hc
  have := precio_ensanche J 33
  omega

theorem marcas_separadas (hs : ConcentracionPesos) (a : ℕ) (ha : 0<a) :
    ∃ E : ℕ, ∀ {n k x b L : ℕ} {I : Finset ℕ}, 0<x → x<2^b → 2*k≤n →
      (∀ t, t<n → ¬Copia34 x t → ∃ i≤33, ∃ u ∈ I, u≤t+i ∧ t+i<u+L) →
      a*(k/(b+L+66)).log2 ≤ I.card+E := by
  obtain ⟨E,hE⟩ := escalas_locales hs a ha
  refine ⟨E,?_⟩
  intro n k x b L I hx hb hk hm
  have hc : Cubre (Malo x 33) n (L+33) (I.image (·-33)) := by
    intro t ht hd
    obtain ⟨i,hi,u,hu,h1,h2⟩ := hm t ht (fun h => obstaculo34 hx h hd)
    exact ⟨u-33,mem_image_of_mem (fun v => v-33) hu,by omega,by omega⟩
  have hi := hE hx hb hk (by omega) hc
  rw [show b+33+(L+33)=b+L+66 by omega] at hi
  exact hi.trans (Nat.add_le_add_right card_image_le _)

#check locales
#check marcas_separadas
#print axioms locales
#print axioms marcas_separadas
end Camaleonas.Intervalos
