import CensoTrasladado

/-!
  Test de retirada en el módulo de la muestra y en el módulo diferente
  de la respuesta. El exponente no exige una potencia del precio H.
-/
namespace Destino
open Finset CollatzLocal Narrow Compact Fold Fold.Header FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
variable {x y z u v a b c d i j k m t s r D R P B N M : ℕ}
variable {L Q e h : ℕ}
open Salidas Reinicios Longitud Raices Five
variable {X Y K : ℕ}
open IgualdadIdentitaria Ratón.Tronco Power Descent CollatzPosDens
local notation "clk" => CollatzLocal.Power.clock
set_option exponentiation.threshold 1000000
open CollatzLocal.Ceiling
open Auditoria Auditoria.Arbol
variable {H : ℕ}

theorem Recoge.admite (h : Recoge M r N k X H) (hm : Minimo m)
    (hx : m≤X) {f : ℕ → Prop} (hf : f m) :
    N ≤ H*cantidadAP (fun z => f (dos k z)) N M r :=
  (h m hm hx).trans (Nat.mul_le_mul_left _ (amplia fun _ e => e.symm ▸ hf))

theorem Recoge.retirar (h : Recoge M r N k X H) (ha : a∈padres)
    (hc : H*cantidadAP (fun z => dos k z%MF=a) N M r<N) :
    ∀ t, Progresion MF a t ≤ X → Menor (Progresion MF a t) := by
  intro t ht
  by_contra hn
  have hp : 0<Progresion MF a t := by
    have hv := (en_rango ha).1;clear * - hv;unfold Progresion;omega
  have hu : Progresion MF a t%MF=a := by
    rw [Progresion,Nat.mul_add_mod,Nat.mod_eq_of_lt (en_rango ha).2]
  exact hc.not_ge (h.admite ((sin_menor hp).mpr hn) ht (f:=fun y => y%MF=a) hu)

theorem Recoge.unidad (h : Recoge M r N k X H)
    (hc : H*cantidadAP (fun z => dos k z≠1) N M r<N) :
    ∀ x, 0<x → x≤X → LlegaA1 x := by
  intro x hx he
  obtain ⟨u,hm,hu,hx'⟩ := Raices.existe hx
  rw [llega_a_1_iff]
  by_cases he' : u=1
  · rwa [he'] at hu
  exact (hc.not_ge (h.admite hm (hx'.trans he) (f:=fun y => y≠1) he')).elim

theorem recoge_padre (hr : r<MF) (datos : Datos) (hx : 0<X) (hk : X<2^(19+k))
    (hn : 2^(gasto (peso 16 r))*techoP (rim X)≤N) :
    Recoge MF r N k X (2^(gasto (peso 16 r))*costeP (rim X)) :=
  recoge (modulos hr) datos hx hk hn

theorem recoge_general (hM : 0<M) (hr : r<2^(7*M^2)) (datos : Datos)
    (hx : 0<X) (hk : X<2^(19+k)) (hn : 2^(12*M^2)*techoP (rim X)≤N) :
    Recoge M r N k X (2^(12*M^2)*costeP (rim X)) := by
  obtain ⟨_,_,h⟩ := comun hM
  exact recoge (h r hr) datos hx hk hn

#print axioms Recoge.admite
#print axioms Recoge.retirar
#print axioms Recoge.unidad
#print axioms recoge_padre
#print axioms recoge_general
end
end Destino
