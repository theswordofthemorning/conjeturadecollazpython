/- El máximo de la diferencia de pesos puede ser mucho menor que
   el número total de discrepancias. En un desplazamiento lo acota h. -/
import IntervalosCortos
namespace Camaleonas.Intervalos
open Salidas Subespacios TresUnos Finset PasoGiro

def Balance (x y n H : ℕ) : Prop :=
  ∀ i, i≤n → peso i x≤peso i y+H ∧ peso i y≤peso i x+H

/-- Premisa obtenida por escrito mediante formas ampliadas. -/
def ConcentracionPesos : Prop :=
  ∀ r : ℕ, ∃ K : ℕ, ∀ {n b x y H : ℕ} {J : Finset (ℕ × ℕ)},
    0<x → 0<y → x<2^b → y<2^b → iterar n x≠iterar n y →
    16*b≤n → J.card≤r → 32*(∑ u ∈ J, u.2)≤n →
    Variables (Distinta x y) n J → Balance x y n H → n<K*(H+1)

theorem total (x y n : ℕ) : Balance x y n (desacuerdos n x y) := by
  intro i hi
  have hv := ventaja_peso i x y
  have hd := desacuerdos_suma i (n-i) x y
  rw [Nat.add_sub_of_le hi] at hd
  unfold desacuerdos at *
  omega

theorem reducir (hs : ConcentracionPesos) : Concentracion := by
  intro r
  obtain ⟨K,hK⟩ := hs r
  exact ⟨K,fun hx hy hb hc hn hl hr hd hv =>
    hK hx hy hb hc hn hl hr hd hv (total _ _ _)⟩

theorem desfase (x n h : ℕ) : Balance x (iterar h x) n h := by
  intro i _
  have hv := producto_pesos h i x
  rw [add_comm,producto_pesos] at hv
  have := longitud_peso h x
  have := longitud_peso h (iterar i x)
  omega

#print ConcentracionPesos
#print axioms reducir
#print axioms desfase
end Camaleonas.Intervalos
