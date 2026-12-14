/- Exclusión de toda relación con coeficientes pequeños en la
   ampliación. G contiene los exponentes enteros tras el traslado. -/
import SumaSeparada
namespace Camaleonas.Intervalos
open Salidas Subespacios Finset
variable {n x y d e : ℕ} {S G : Finset ℕ} {c : ℕ → ℕ → ℤ}

theorem fila (hg : Salto G e) {b : ℕ → ℤ}
    (hb : ∀ j ∈ G, (b j).natAbs<3^e) (hn : ∃ j ∈ G, b j≠0) :
    (∑ j ∈ G, b j * (3:ℤ)^j)≠0 := by
  have := suma_separada (f:=fun _ => 1) (by decide : 0<3) hg
    (by simp) (by simp) hb hn
  simpa using this

theorem dos_valoraciones (hn : iterar n x≠iterar n y)
    (hs : Salto S d) (hg : Salto G e)
    (ht : ∀ t ∈ S, t≤n ∧ (t=n ∨ Distinta x y t))
    (hc : ∀ t ∈ S, ∀ j ∈ G, (c t j).natAbs<3^e)
    (hb : ∀ t ∈ S, (∑ j ∈ G, (c t j).natAbs*3^j)<2^d)
    (hz : ∃ t ∈ S, ∃ j ∈ G, c t j≠0) :
    (∑ t ∈ S, ∑ j ∈ G, c t j * (3^j * (coord n x y t:ℤ)))≠0 := by
  let b (t : ℕ) := ∑ j ∈ G, c t j * (3:ℤ)^j
  have hv (t : ℕ) (h : t ∈ S) : factor n x y t≠0 := by
    have he : iterar t x≠iterar t y := by
      intro hf
      apply hn
      rw [←Nat.add_sub_of_le (ht t h).1,sumar,sumar,hf]
    unfold factor
    exact mul_ne_zero (pow_ne_zero _ (by decide)) (by omega)
  have hu (t : ℕ) (h : t ∈ S) (u : ℕ) (h1 : u ∈ S) (h2 : t<u) :
      Nat.Coprime 2 (factor n x y t) := by
    have := (ht u h1).1
    exact coprimo ((ht t h).2.resolve_left (by omega))
  have ha (t : ℕ) (h : t ∈ S) : (b t).natAbs<2^d := by
    apply lt_of_le_of_lt _ (hb t h)
    unfold b
    clear hg hc hb hz b
    induction G using Finset.induction_on with
    | empty => simp
    | @insert j J hj ih =>
      rw [sum_insert hj,sum_insert hj]
      refine le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ?_ ?_)
      · rw [Int.natAbs_mul,Int.natAbs_pow]; exact le_rfl
      · exact ih
  obtain ⟨t,ht',hz'⟩ := hz
  have hw : ∃ i ∈ S, b i≠0 := ⟨t,ht',fila hg (hc t ht') hz'⟩
  have he := suma_separada (by decide : 0<2) hs hv hu ha hw
  simp only [b, Finset.sum_mul,mul_assoc] at he
  exact he

#print axioms fila
#print axioms dos_valoraciones
end Camaleonas.Intervalos
