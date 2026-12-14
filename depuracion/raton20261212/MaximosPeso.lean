/- Máximos estrictos de b s(t,x) − c t. Se usa el primer cruce de una altura. -/
import PrefijoControlado

namespace Camaleonas
open Salidas TresUnos Copa

def SinTecho (x c b : Nat) := ∀ H : Nat, ∃ n, c*n+H < b*peso n x

def MaximoPeso (x c b n : Nat) :=
  ∀ t, t<n → b*peso t x+c*(n-t)<b*peso n x

theorem primer_maximo {x c b H N : Nat} (he : c*N+H<b*peso N x) :
    ∃ n, c*n+H<b*peso n x ∧ MaximoPeso x c b n := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases hh : ∃ t, t<N ∧ c*t+H<b*peso t x
    · obtain ⟨t,ht,hs⟩ := hh
      exact ih t ht hs
    refine ⟨N,he,?_⟩
    intro t ht
    have ha := Nat.le_of_not_gt (fun h => hh ⟨t,ht,h⟩)
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left c (Nat.le_of_lt ht)
    omega

theorem maximos_arbitrarios {x c b : Nat} (hh : SinTecho x c b) (N : Nat) :
    ∃ n, N≤n ∧ c*n<b*peso n x ∧ MaximoPeso x c b n := by
  obtain ⟨m,h⟩ := hh (b*N)
  obtain ⟨n,he,hn⟩ := primer_maximo h
  have hp := Nat.mul_le_mul_left b (Dirigir.peso_le n x)
  refine ⟨n,?_,by omega,hn⟩
  exact Nat.le_of_not_gt fun hs => by
    have := Nat.mul_le_mul_left b (Nat.le_of_lt hs)
    omega

theorem cambiar_pendiente {L n s H : Nat} (hh : 63*n<100*s+63*L) (hs : H+41202*L≤n) :
    41201*n+H<65400*s := by omega

theorem primera_pendiente {x : Nat} (hx : 0<x) (hn : ¬ Llega x) :
    SinTecho x 41201 65400 := by
  intro H
  let n := H+654*63*(x.log2+1)
  have hh : ¬ FrecuenciaSesentaTres.Antes x (n+80) := by
    rintro ⟨t,_,ht⟩
    exact hn ⟨t,ht⟩
  have := FrecuenciaSesentaTres.alto hx hh
  have hs : H+41202*(x.log2+1)≤n := Nat.le_refl _
  exact ⟨n,cambiar_pendiente this hs⟩

theorem acotado {x c b : Nat} (hn : ¬SinTecho x c b) :
    ∃ B, ∀ n, b*peso n x≤c*n+B := by
  apply Classical.byContradiction
  intro hh
  apply hn
  intro H
  apply Classical.byContradiction
  intro ht
  exact hh ⟨H,fun n => Nat.le_of_not_gt (fun he => ht ⟨n,he⟩)⟩

inductive Escalon : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | uno : Escalon 654 412 85 34 41201 65400 236 355
  | dos : Escalon 569 378 120 48 236 355 103 140
  | tres : Escalon 449 330 200 80 103 140 1 1

theorem elegir_escalon {x : Nat} (hx : 0<x) (hn : ¬ Llega x) :
    ∃ u q d w c b e f B, Escalon u q d w c b e f ∧
      SinTecho x c b ∧ ∀ n, f*peso n x≤e*n+B := by
  have h₁ := primera_pendiente hx hn
  by_cases h₂ : SinTecho x 236 355
  · by_cases h₃ : SinTecho x 103 140
    · exact ⟨_,_,_,_,_,_,_,_,0,.tres,h₃,fun n => by simpa using Dirigir.peso_le n x⟩
    obtain ⟨B,hb⟩ := acotado h₃
    exact ⟨_,_,_,_,_,_,_,_,B,.dos,h₂,hb⟩
  obtain ⟨B,hb⟩ := acotado h₂
  exact ⟨_,_,_,_,_,_,_,_,B,.uno,h₁,hb⟩

#print axioms primer_maximo
#print axioms primera_pendiente
#print axioms elegir_escalon
end Camaleonas
