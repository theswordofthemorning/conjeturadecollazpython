import LecturaDeRamas

/-!
  Pruebas finitas desde 32 veces el tope del sitio a leer. Se reserva
  un factor 2^K cuando la muestra es una progresión general.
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
open CollatzLocal.Fold Gate Ceiling
open Longitud Raices IgualdadIdentitaria Power Destino
variable {M X Y : ℕ}
local notation "clk" => CollatzLocal.Power.clock
open Auditoria Auditoria.Arbol

def conjunto (f : ℕ → Prop) (N M r : ℕ) := {x∈range N | f (M*x+r)}

theorem en_muestra {f : ℕ → Prop} (hx : x<N) (he : f (M*x+r)) :
    x∈conjunto f N M r := mem_filter.mpr ⟨mem_range.mpr hx,he⟩

def PruebaCorta (M r N d k X : ℕ) : Prop :=
  ∀ u, Minimo u → 1<u → u≤X →
    2^(4*k) ≤ 224*cantidadAP (fun x => Longitud.dos d x=u) N M r

theorem simple (hk : 0<k) (hd : X<2^(19+d)) (hn : 2^(5*k)*rim X≤N) :
    PruebaCorta 1 0 N d k X := by
  intro u hm hu hx
  obtain ⟨a,⟨j,hj,ha⟩,F,hF,h⟩ := situar hm hu hk
    ((Nat.mul_le_mul_left _ (arriba hx)).trans hn)
  apply hF.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x h'
  obtain ⟨h1,r,s,c,h2,_⟩ := h x h'
  apply en_muestra (f:=fun x => Longitud.dos d x=u) (M:=1) (r:=0) h1
  rw [one_mul,add_zero]
  exact leer h2 hm (hx.trans_lt hd) hj ha

theorem progresion (h : Cabe M r t K) (hk : 0<k) (hd : X<2^(19+d))
    (hn : 2^K*(2^(5*k)*rim X)≤2*N) : PruebaCorta M r N d k X := by
  intro u hm hu hx
  obtain ⟨a,⟨j,hj,ha⟩,F,hF,h'⟩ := situar hm hu hk (N:=2^(5*k)*rim X)
    (Nat.mul_le_mul_left _ (arriba hx))
  have hi (x : ℕ) (hF : x∈F) :
      ∃ i, i < N ∧ tmap^[t] (M*i+r)=x ∧ Longitud.dos d (M*i+r)=u := by
    obtain ⟨h1,q,s,c,h2,_⟩ := h' x hF
    obtain ⟨i,hi,he,b,hb,hz⟩ := h _ h2.impar.pos h2.unidad
    have hl := (hi.trans_lt (Nat.mul_lt_mul_of_pos_left h1 (Nat.two_pow_pos K))).trans_le hn
    exact ⟨i,by omega,he,calcar h2 hm (hx.trans_lt hd) hj ha hb hz he⟩
  choose! f hf using hi
  refine hF.trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn f ?_ ?_))
  · exact fun x hx => en_muestra (f:=fun x => Longitud.dos d x=u) (M:=M) (r:=r)
      (hf x hx).1 (hf x hx).2.2
  intro x hx y hy he
  have hh := (hf x hx).2.1
  rw [he,(hf y hy).2.1] at hh
  exact hh.symm

theorem PruebaCorta.retirar (h : PruebaCorta M r N d k X) (ha : a∈padres)
    (hc : 224*cantidadAP (fun z => Longitud.dos d z%MF=a) N M r<2^(4*k)) :
    ∀ t, Progresion MF a t ≤ X → Menor (Progresion MF a t) := by
  intro t ht
  have hp : 1<Progresion MF a t := by
    have hv := (en_rango ha).1;clear * - hv;unfold Progresion;omega
  have hu : Progresion MF a t%MF=a := by
    rw [Progresion,Nat.mul_add_mod,Nat.mod_eq_of_lt (en_rango ha).2]
  by_contra hn
  have hh := h _ ((sin_menor (by omega)).mpr hn) hp ht
  exact hc.not_ge (hh.trans (Nat.mul_le_mul_left _ (amplia
    fun _ he => (congrArg (· % MF) he).trans hu)))

theorem PruebaCorta.unidad (h : PruebaCorta M r N d k X)
    (hc : 224*cantidadAP (fun z => Longitud.dos d z≠1) N M r<2^(4*k)) :
    ∀ x, 0<x → x≤X → LlegaA1 x := by
  intro x hx he
  obtain ⟨u,hm,hu,hx'⟩ := Raices.existe hx
  rw [llega_a_1_iff]
  by_cases he' : u=1
  · rwa [he'] at hu
  have hh := h _ hm (by have := hm.1;omega) (hx'.trans he)
  exact (hc.not_ge (hh.trans (Nat.mul_le_mul_left _ (amplia
    fun _ h1 h2 => he' (h1.symm.trans h2))))).elim

#print axioms en_muestra
#print axioms simple
#print axioms progresion
#print axioms PruebaCorta.retirar
#print axioms PruebaCorta.unidad
end
end Rapidez
