import ControlMinimo
import BandaComun

/-!
  En la muestra natural N/3 < z < N no se paga la comparación de
  progresiones. La misma banda da un suelo para el átomo de cada mínimo.
-/
namespace Longitud
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open Salidas Reinicios
open scoped Classical
noncomputable section
variable {p q : Pt} {x P : ℝ} {n j a b w r k N m t : ℕ}
variable {C i d u z : ℕ} {U V F : ℕ → Prop}
open Auditoria Auditoria.Arbol Filter Topology
open CollatzLocal CollatzLocal.Descent CollatzLocal.Narrow.TailDensity
open CollatzLocal.Power
local notation "ℓ" => Ritmo.rango
variable {L M : ℕ} {ρ ε π : ℝ}
variable {H X T D : ℕ}
open CollatzLocal.Ceiling
variable {B : ℕ}
local notation "clk" => CollatzLocal.Power.clock
open CollatzPosDens Raices IgualdadIdentitaria Ratón.Tronco
set_option exponentiation.threshold 1000000

theorem ampliar_lectura (h : Encuentra 10.42818 a z) (ha : 0<a) : Encuentra 10.42819 a z := by
  obtain ⟨hz,t,ht,he⟩ := h
  have hl := Real.log_nonneg ((one_le_div (by positivity : (0:ℝ)<a)).mpr
    (Nat.cast_le.mpr hz))
  exact ⟨hz,t,ht.trans (Nat.floor_mono
    (mul_le_mul_of_nonneg_right (by norm_num) hl)),he⟩

theorem natural (datos : Datos) (hm : Minimo m) (hn : techoP (rim m)≤N)
    (hd : m<2^(19+d)) {V : ℕ → Prop} (hv : ∀ z, dos d z=m → V z) :
    N ≤ costeP (rim m)*(BandaComun.intervalo V N).card := by
  obtain ⟨a,ho,ha,hu,j,hj,he⟩ := proxima hm
  have hh := (menor_techo hu).trans hn
  obtain ⟨A,hA,h⟩ := datos.visitar ho ha (base_sitio hm hu he) hh
  have hl : 3*a≤N := (Nat.mul_le_mul_right a ((by decide : 3≤2^2).trans
    (Nat.pow_le_pow_right (by decide) (by decide : 2≤840164)))).trans hh
  refine h.trans (Nat.mul_le_mul (menor_precio hu) (card_le_card ?_))
  intro z hz
  obtain ⟨up,below,odd,_,via⟩ := hA z hz
  have ha' : a≤z := by clear * - hl up;omega
  exact mem_filter.mpr ⟨mem_range.mpr below,up,odd,hv z
    (lectura_dos hm hj ho.pos he hd le_rfl (ampliar_lectura ⟨ha',via⟩ ho.pos))⟩

theorem natural_padre (datos : Datos) (hr : r∈padres) (hd : X<2^(19+d))
    (hn : techoP (rim X)≤N)
    (hc : costeP (rim X)*(BandaComun.intervalo (fun z => dos d z%MF=r) N).card<N) :
    ∀ t, Progresion MF r t ≤ X → Menor (Progresion MF r t) := by
  intro t ht
  by_contra hv
  have hp : 0<Progresion MF r t := by
    have hg := (en_rango hr).1;clear * - hg;unfold Progresion;omega
  have hu : Progresion MF r t%MF=r := by
    rw [Progresion,Nat.mul_add_mod,Nat.mod_eq_of_lt (en_rango hr).2]
  apply hc.not_ge
  apply le_trans _ (Nat.mul_le_mul_right _ (menor_precio (arriba ht)))
  exact natural datos ((sin_menor hp).mpr hv)
    ((menor_techo (arriba ht)).trans hn) (ht.trans_lt hd)
    fun _ he => (congrArg (· % MF) he).trans hu

theorem piso_atomo (datos : Datos) (hm : Minimo m) : 3 ≤ (costeP (rim m):ℝ)*atomo m := by
  apply BandaComun.inferior (Raices.limite (·=m))
  filter_upwards [eventually_ge_atTop (techoP (rim m))] with N hn
  apply natural datos hm hn (d:=m) (lt_of_le_of_lt (Nat.le_add_left m 19) Nat.lt_two_pow_self)
  intro z hz
  unfold dos at hz
  have ha := Lector.leido (show Lector.leer z (Lector.largo z) 2 m ≠ 0 by
    rw [hz]; exact hm.1.ne')
  have he := (Lector.autorizado ha).2
  rw [hz] at he
  exact ⟨m,hm,rfl,he⟩

theorem piso_padre (datos : Datos) (hm : Minimo m) :
    3 ≤ (costeP (rim m):ℝ)*Raices.carga (m%MF) :=
  (piso_atomo datos hm).trans (mul_le_mul_of_nonneg_left
    (Raices.mon (F:=(·=m)) (G:=fun n => n%MF=m%MF) (fun _ _ he => congrArg (· % MF) he))
    (Nat.cast_nonneg _))

end
#print axioms natural
#print axioms natural_padre
#print axioms piso_atomo
#print axioms piso_padre
end Longitud
