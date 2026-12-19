import MuestraFinita
import PadresLargos

/-!
  Si hay un mínimo ≤X aparece con multiplicidad explícita en la lectura
  FINITA, cualquiera que sea la progresión elegida dentro del presupuesto.
  Se incluye un test suficiente de retirada por debajo de X.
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
open Raices IgualdadIdentitaria

def fondos (X : ℕ) := 4*precio_sitio (2*X)

theorem Cupo.minimo (h : Cupo X N M b) (hm : Minimo u) (hx : u≤X) :
    N ≤ fondos X*cantidadAP (ver u) N M b := by
  obtain ⟨s,hs,ha,hb,he⟩ := inmediata hm.1
  have hu : rim u ≤ 2*X := by unfold rim; clear * - hx; omega
  refine h.visible (hb.trans hu) ha he ?_
  intro z hv hz
  apply lectura hm hs ha rfl hv
  exact (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left 4 hx)).trans hz

theorem amplia (h : ∀ x, F x → V x) : cantidadAP F N M b ≤ cantidadAP V N M b :=
  card_le_card fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,h _ (mem_filter.mp hi).2⟩

theorem Cupo.por_padre (h : Cupo X N M b) (hm : Minimo u) (hx : u≤X) (hr : u%MF=r) :
    N ≤ fondos X*cantidadAP (Longitud.lecturaPadre r) N M b := by
  refine (h.minimo hm hx).trans (Nat.mul_le_mul_left _ (amplia ?_))
  intro z he
  exact (congrArg (· % MF) he).trans hr

theorem Cupo.retirar (h : Cupo X N M b) (hr : r ∈ padres)
    (hc : fondos X*cantidadAP (Longitud.lecturaPadre r) N M b < N) :
    ∀ t, Progresion MF r t ≤ X → Menor (Progresion MF r t) := by
  intro t ht
  by_contra hn
  have hp : 0<Progresion MF r t := by
    have hv := (en_rango hr).1;clear * - hv;unfold Progresion;omega
  have hu : Progresion MF r t % MF = r := by
    rw [Progresion,Nat.mul_add_mod,Nat.mod_eq_of_lt (en_rango hr).2]
  exact hc.not_ge (h.por_padre ((sin_menor hp).mpr hn) ht hu)

theorem Cupo.unidad (h : Cupo X N M b)
    (hc : fondos X*cantidadAP (fun z => ¬ ver 1 z) N M b < N) :
    ∀ x, 0<x → x≤X → LlegaA1 x := by
  intro x hx he
  obtain ⟨u,hm,hu,hx'⟩ := Raices.existe hx
  rw [llega_a_1_iff]
  by_cases he' : u=1
  · rwa [he'] at hu
  have hh : ∀ z, ver u z → ¬ ver 1 z := fun _ h1 h2 => he' (h1.symm.trans h2)
  exact (hc.not_ge ((h.minimo hm (hx'.trans he)).trans
    (Nat.mul_le_mul_left _ (amplia hh)))).elim

theorem suficiente (hM : 0<M)
    (hn : techo (2*X)≤N) (hv : 4*precio_sitio (2*X)*2^(4*X) ≤ N)
    (hl : (2*max M b)^grado (freno (2*X)) (precio_sitio (2*X)) ≤ N) :
    Cupo X N M b := ⟨hn,hasta_potencia hM hl,hv⟩

end
#print axioms Cupo.minimo
#print axioms Cupo.por_padre
#print axioms Cupo.retirar
#print axioms Cupo.unidad
#print axioms suficiente
end Longitud
