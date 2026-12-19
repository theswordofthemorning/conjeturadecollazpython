import BandaCuatroQuintos
import RetiroDirecto

/-!
  Cada nodo interno sirve para el lector. Al ser coprimo con tres,
  se inyecta directamente en la progresión conservando la diana.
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

theorem precio_leer (h : Nodo a x r s c) : r+s ≤ Lector.largo x := by
  have hl : ((r+s:ℕ):ℝ) ≤ 10.42819*Real.log ((x:ℝ)/(1:ℕ)) := by
    rw [Nat.cast_one,div_one,Nat.cast_add]
    exact (absoluto h).2.trans (mul_le_mul_of_nonneg_right (by norm_num)
      (Real.log_natCast_nonneg x))
  exact (Nat.le_floor hl).trans (reloj_largo (by decide : 0<1) h.impar.pos)

theorem leer (h : Nodo a x r s c) (hm : Minimo u) (hd : u<2^(19+d))
    (hi : j≤2) (ha : collatz^[j] u=a) :
    Longitud.dos d x=u :=
  Lector.coincide hm (Lector.lectura.mpr
    ⟨Letras.necesario hm hd,hm.1,_,precio_leer h,_,hi,h.camino.ordinary.trans ha.symm⟩)

theorem calcar (h : Nodo a x r s c) (hm : Minimo u) (hd : u<2^(19+d))
    (hi : j≤2) (ha : collatz^[j] u=a) (ht : t≤2*b) (hb : 2^b*x≤z)
    (he : tmap^[t] z=x) : Longitud.dos d z=u := by
  have hg := reloj_paga h.impar.pos hb ht
  have hh := precio_leer h
  refine Lector.coincide hm (Lector.lectura.mpr
    ⟨Letras.necesario hm hd,hm.1,r+s+clk z t,by omega,_,hi,?_⟩)
  rw [Function.iterate_add_apply,ordinary,show Slide.advance z t=x from he,h.camino.ordinary,ha]

theorem situar (hm : Minimo u) (hu : 1<u) (hk : 0<k)
    (hn : 2^(5*k)*rim u ≤ N) :
    ∃ a, (∃ j≤2, collatz^[j] u=a) ∧
      ∃ F : Finset ℕ, 2^(4*k) ≤ 224*F.card ∧ ∀ x∈F, x<N ∧ Interior a k x := by
  obtain ⟨a,ho,h3,hr,j,hj,he⟩ := proxima hm
  have hv := antecesor (k:=0) hm ho.pos (show collatz^[j] u=collatz^[0] a from he)
  obtain ⟨F,hF,_,hf⟩ := muchos (hu.trans_le hv) ho h3 hk
  refine ⟨a,⟨j,hj,he⟩,F,hf,?_⟩
  intro x hx
  obtain ⟨r,s,c,h,hi⟩ := hF _ hx
  exact ⟨(interior h hi).trans_le ((Nat.mul_le_mul_left _ hr).trans hn),hF _ hx⟩

#print axioms precio_leer
#print axioms leer
#print axioms calcar
#print axioms situar
end
end Rapidez
