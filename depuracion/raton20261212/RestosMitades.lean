/- Reducción de los tres mínimos a las mitades que quedan tras los criterios efectivos. -/
import CadaVeinte
import DispersionOnce
namespace Camaleonas
open Salidas TresUnos TresNiveles Copa

def Resuelta (j x : Nat) := Centro j x ∨ Racional j x ∨ Interior j x

theorem resuelta_desde_uno {u q k x : Nat} (hf : FilaDePeso u q) (hk : 0<k)
    (hx : 0<x) (hp : peso (u*k) x=q*k) (hs : Resuelta (u*k) x) :
    (2^u*q^q*(u-q)^(u-q))^k ≤ x*(u^u)^k := by
  rcases hs with hc|hr|hi
  · exact centro_desde_uno hf hk hx hp hc
  · exact fraccion_desde_uno hf hk hx hp hr
  · exact interior_desde_uno hf hk hx hp hi

def Pendiente (P : Nat → Nat → Prop) (u q d w k A : Nat) :=
  ∀ x, x%3≠0 → peso (u*k) x=q*k → ¬ Resuelta (u*k) x → ¬ P (u*k) x →
    27*2^(d*k)*A < 3^(w*k)*x

def Restantes (P : Nat → Nat → Prop) :=
  ∀ A B, ∃ k, B≤k ∧ Pendiente P 654 412 85 34 k A ∧ Pendiente P 569 378 120 48 k A ∧
    Pendiente P 449 330 200 80 k A

theorem recuperar {u q d w k A : Nat} {P : Nat → Nat → Prop} (hf : FilaDePeso u q)
    (hm : Margen u q d w) (hk : 0<k) (ha : 27*A<2^k)
    (hl : Pendiente P u q d w k A) :
    ∀ x, x%3≠0 → peso (u*k) x=q*k → ¬ P (u*k) x → 27*2^(d*k)*A < 3^(w*k)*x := by
  intro x hx hp hn
  by_cases hs : Resuelta (u*k) x
  · exact usar_margen hf hm ha (resuelta_desde_uno hf hk (by omega) hp hs)
  exact hl x hx hp hs hn

theorem suficientes_efectivos (hl : Restantes (fun _ _ => False))
    {x : Nat} (hx : 0<x) : Llega x := by
  apply TresNiveles.suficiente _ hx
  intro A B
  obtain ⟨k,hk,h₁,h₂,h₃⟩ := hl A (B+(27*A).log2+1)
  have ha : 27*A<2^k := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨m₁,m₂,m₃⟩ := margenes
  exact ⟨k,by omega,
    fun y hy hp => recuperar (by unfold FilaDePeso; omega) m₁ (by omega) ha h₁ y hy hp id,
    fun y hy hp => recuperar (by unfold FilaDePeso; omega) m₂ (by omega) ha h₂ y hy hp id,
    fun y hy hp => recuperar (by unfold FilaDePeso; omega) m₃ (by omega) ha h₃ y hy hp id⟩

theorem suficientes_con_intervalos {D K : Nat} (he : Insumo D K)
    (hl : Restantes (Cerca D)) {x : Nat} (hx : 0<x) : Llega x := by
  apply suficientes_lejos he _ hx
  intro A B
  obtain ⟨k,hk,h₁,h₂,h₃⟩ := hl A (B+(27*A).log2+1)
  have ha : 27*A<2^k := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨m₁,m₂,m₃⟩ := margenes
  exact ⟨k,by omega,recuperar (by unfold FilaDePeso; omega) m₁ (by omega) ha h₁,
    recuperar (by unfold FilaDePeso; omega) m₂ (by omega) ha h₂,
    recuperar (by unfold FilaDePeso; omega) m₃ (by omega) ha h₃⟩

#print axioms resuelta_desde_uno
#print axioms suficientes_efectivos
#print axioms suficientes_con_intervalos
end Camaleonas
