import PasosFuturos
import LlegadasDensas
import Cola

/-!
  Se toma el mínimo hacia delante, con fecha libre y admitiendo cero
  como fecha. A diferencia del mínimo de componente, depende del origen
  incluso dentro de una misma clase de reunión.
-/
namespace Futuro
open Finset Filter Topology CollatzLocal CollatzPosDens
open Narrow Narrow.TailDensity Gate Passage Ceiling
open Raices IgualdadIdentitaria Ratón.Tronco
open scoped Classical
noncomputable section
variable {a b c d e i j k m n x y z B D H K M N T : ℕ}
variable {p q ε : ℝ} {F G : ℕ → Prop} {S U : Finset ℕ}
set_option exponentiation.threshold 1000000

theorem alcanza (x : ℕ) : ∃ b : ℕ, ∃ i, collatz^[i] x=b := ⟨x,0,rfl⟩
def minimo (x : ℕ) := Nat.find (alcanza x)
theorem fecha (x : ℕ) : ∃ i, collatz^[i] x=minimo x := Nat.find_spec (alcanza x)
theorem baja (x i : ℕ) : minimo x≤collatz^[i] x := Nat.find_min' (alcanza x) ⟨i,rfl⟩
theorem partida (x : ℕ) : minimo x≤x := baja x 0
theorem positivo (hx : 0<x) : 0<minimo x := by
  obtain ⟨i,hi⟩ := fecha x
  exact (positivo_c hx i).trans_eq hi

theorem mismo (x : ℕ) : Identicos x (minimo x) := by
  obtain ⟨i,hi⟩ := fecha x
  exact identicos.mpr ⟨i,0,hi⟩

theorem igualdad :
    minimo x=b ↔ (∀ j, b≤collatz^[j] x) ∧ ∃ i, collatz^[i] x=b := by
  constructor
  · rintro rfl
    exact ⟨baja x,fecha x⟩
  rintro ⟨h,i,hi⟩
  obtain ⟨j,hj⟩ := fecha x
  exact le_antisymm ((baja x i).trans_eq hi) ((h j).trans_eq hj)

theorem posterior (h : minimo x=b) : ∀ i, b≤collatz^[i] b := by
  obtain ⟨hh,j,hj⟩ := igualdad.mp h
  intro i
  rw [←hj,←Function.iterate_add_apply]
  exact hj.trans_le (hh _)

theorem entrada : minimo x=b ↔ AtSite b b x ∧ (∀ i, b≤collatz^[i] b) := by
  constructor
  · intro h
    obtain ⟨hl,hit⟩ := igualdad.mp h
    refine ⟨⟨Nat.find hit,Nat.find_spec hit,fun j hj =>
      lt_of_le_of_ne (hl j) (fun hv => Nat.find_min hit hj hv.symm)⟩,posterior h⟩
  rintro ⟨⟨i,hi,h0⟩,hh⟩
  refine igualdad.mpr ⟨?_,i,hi⟩
  intro j
  rcases lt_or_ge j i with he|he
  · exact (h0 _ he).le
  rw [← Nat.sub_add_cancel he,Function.iterate_add_apply,hi]
  apply hh

theorem estable (b : ℕ) : After (b+1) (fun x => minimo x=b) := by
  intro x hx
  exact entrada.trans ((and_congr_left' (site_stable le_rfl x hx)).trans entrada.symm)

theorem suelo (hb : Bottom b) : minimo b=b := by
  apply igualdad.mpr
  refine ⟨fun i => le_of_not_gt (fun h => ?_),0,rfl⟩
  exact stays hb.1 ⟨⟨0,rfl⟩,hb.2.2⟩ le_rfl ⟨i,h⟩

theorem unidad (hb : 0<b) (hu : ¬3 ∣ b) (h : minimo x=b) : Bottom b := by
  have hv := posterior h
  have ho : Odd b := by
    have he := hv 1
    rw [Function.iterate_one,collatz] at he
    rw [Nat.odd_iff]
    split at he <;> omega
  refine ⟨ho,hu,fun j => ?_⟩
  obtain ⟨i,_,hi⟩ := eleva ho j
  exact (hv _).trans_eq hi

theorem desde_fondo (h : y ∈ arrivals b N) : minimo y=b := igualdad.mpr (marca h).2

#print axioms igualdad
#print axioms posterior
#print axioms entrada
#print axioms estable
#print axioms suelo
#print axioms unidad
end
end Futuro
