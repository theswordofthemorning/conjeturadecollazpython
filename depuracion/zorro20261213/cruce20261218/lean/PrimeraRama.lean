import ReservasRapidas

/-!
  Se conserva la primera entrada en [1,a] después de cada inversión.
  No se supone que la órbita de la diana sea aperiódica.
-/
namespace Rapidez
open Finset Ratón.Flexible
variable {a b c d e i j k r s t x y z n u v N L H K : ℕ}
local notation "U" => (10000000:ℕ)
local notation "W" => (1000000:ℕ)
local notation "A" => (24082246:ℕ)
local notation "B" => (17411012:ℕ)
noncomputable section
open CollatzPosDens CollatzLocal
open scoped Classical
variable {S : Finset ℕ} {V : ℕ → Prop}
open FourRoute CollatzPosDens.Level.FixedTime

structure Sobre (a y x i : ℕ) : Prop where
  llega : collatzAccel^[i] y=x
  previa : ∀ k < i, a<collatzAccel^[k] y

theorem Sobre.cero (a x : ℕ) : Sobre a x x 0 := ⟨rfl,fun _ h => by omega⟩

theorem Sobre.trans (h : Sobre a y x i) (g : Sobre a x z j) :
    Sobre a y z (i+j) := by
  constructor
  · rw [Nat.add_comm,Function.iterate_add_apply,h.llega,g.llega]
  intro k hk
  rcases lt_or_ge k i with hx|hx
  · exact h.previa _ hx
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hx
  rw [Nat.add_comm i,Function.iterate_add_apply,h.llega]
  exact g.previa n (by omega)

theorem Sobre.unica (h : Sobre a y a i) (g : Sobre a y a j) : i=j := by
  rcases lt_trichotomy i j with ht|ht|ht
  · exact False.elim ((g.previa _ ht).ne' h.llega)
  · exact ht
  exact False.elim ((h.previa _ ht).ne' g.llega)

structure Nodo (a x r s c : ℕ) : Prop where
  inicio : 1<a
  impar : Odd x
  unidad : ¬3 ∣ x
  tope : c≤7
  bits : 2*r+c≤s
  ancho : Reserva a x r s
  camino : Trace a x r s
  primera : Sobre a x a r

theorem iniciar (ha : 1<a) (ho : Odd a) (hu : ¬3 ∣ a) : Nodo a a 0 0 0 := by
  refine ⟨ha,ho,hu,by decide,by decide,?_,Trace.refl ho.pos,Sobre.cero ..⟩
  simp only [Reserva,pow_zero,one_mul]
  omega

theorem paso (h : Nodo a x r s c) (he : e∈hijos x c) :
    Nodo a (hijo x e) (r+1) (s+e) (saldo c e) ∧ Sobre a (hijo x e) x 1 := by
  obtain ⟨h0,_,hc,ho,hu,hh⟩ := apta he
  have hp := h.bits
  have ht := actualiza (by omega) (by omega : 2*(r+1)≤s+e) h.ancho hh
  have hv : a<hijo x e := mayor h.inicio (by omega : 0<r+1) (by omega) ht
  have hy : Trace x (hijo x e) 1 e := by
    simpa only [Nat.zero_add] using (Trace.refl h.impar.pos).letter h0 ho hh
  have hs : Sobre a (hijo x e) x 1 := ⟨hy.accel h.impar ho,by
    intro i hi
    rw [show i=0 by omega,Function.iterate_zero_apply]
    exact hv⟩
  refine ⟨⟨h.inicio,ho,hu,min_le_left ..,?_,ht,h.camino.trans hy,?_⟩,hs⟩
  · unfold saldo;omega
  rw [Nat.add_comm r]
  exact hs.trans h.primera

#print axioms Sobre.cero
#print axioms Sobre.trans
#print axioms Sobre.unica
#print axioms iniciar
#print axioms paso
end
end Rapidez
