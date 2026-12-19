import ReleerMinimo

/-!
  Se transporta de forma inyectiva la banda de lectura natural. Para
  esta ruta no hace falta el presupuesto de acoplamiento Hasta.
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

theorem redondear (K : ℕ) (h : 0<N) :
    ∃ Y, 2^K*(Y-1)<N ∧ N≤2^K*Y := by
  let Y := (N-1)/2^K+1
  refine ⟨Y,?_,?_⟩
  · rw [show Y-1=(N-1)/2^K by simp only [Y,Nat.add_sub_cancel]]
    have ha := Nat.mul_div_le (N-1) (2^K)
    omega
  have ha := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos K) (y:=Y) (x:=N-1)).mp (Nat.lt_succ_self _)
  rw [Nat.mul_comm Y] at ha
  omega

theorem umbral (hm : 0<m) : 3*(3*m+1) ≤ techoP (rim m) := by
  have hh : 16≤2^840164 := Nat.pow_le_pow_right (by decide : 0<2) (by decide : 4≤840164)
  refine le_trans ?_ (Nat.mul_le_mul_right (rim m) hh)
  unfold rim
  omega

def Recoge (M r N k X H : ℕ) :=
  ∀ m, Minimo m → m≤X → N≤H*cantidadAP (fun x => dos k x=m) N M r

theorem banda_mem {V : ℕ → Prop} (hy : y∈BandaComun.intervalo V Y) :
    y<Y ∧ Y<3*y ∧ Odd y ∧ V y := by
  obtain ⟨ht,h⟩ := mem_filter.mp hy
  exact ⟨mem_range.mp ht,h⟩

theorem recoge (h : Cabe M r d K) (datos : Datos) (hx : 0<X) (hk : X<2^(19+k))
    (hn : 2^K*techoP (rim X)≤N) :
    Recoge M r N k X (2^K*costeP (rim X)) := by
  have hn' : 0<N := by
    apply lt_of_lt_of_le _ hn
    have hp : 0<techoP (rim X) := lt_of_lt_of_le (by positivity) (umbral hx)
    exact Nat.mul_pos (Nat.two_pow_pos _) hp
  obtain ⟨Y,hY,hY'⟩ := redondear K hn'
  have hh := Nat.le_of_mul_le_mul_left (hn.trans hY') (Nat.two_pow_pos _)
  intro m hm hmx
  have hb := (menor_techo (arriba hmx)).trans hh
  have ha := natural datos hm hb (hmx.trans_lt hk) (V:=fun x => dos k x=m) (fun _ => id)
  rw [Nat.mul_assoc]
  refine hY'.trans (Nat.mul_le_mul_left _ (ha.trans (Nat.mul_le_mul
    (menor_precio (arriba hmx)) ?_)))
  apply inyectar h hY
  · intro y hy
    obtain ⟨ht,_,ho,_⟩ := banda_mem hy
    exact ⟨ht,ho⟩
  intro y hy x b hd hf he
  obtain ⟨_,hg,ho,hr⟩ := banda_mem hy
  have := (umbral hm.1).trans hb
  have hv : 3*m+1<y := by clear * - this hg;omega
  exact repetir_lectura hm ho hv hr hd hf he

#print axioms redondear
#print axioms umbral
#print axioms banda_mem
#print axioms recoge
end
end Destino
