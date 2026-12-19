import DianaMinima

/-!
  Dos precios en el muestreo aritmético. El primero paga la protección
  de B, el segundo sólo el encuentro de un valor con Piso.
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

def techoC (a : ℕ) := 2^841393*(22*a)
def costeC (a : ℕ) := 2^424738*(22*a)
def techoP (a : ℕ) := 2^840164*a
def costeP (a : ℕ) := 2^423509*a

theorem primera_corta (datos : Datos) (hb : a≤B) (hc : B<2*a) (ha : ¬3 ∣ a)
    (hn : techoC a ≤ N) (hs : Hasta (freno B) (costeC a) N M b) :
    N ≤ 2*costeC a*cantidadAP (Entra 10.42819 B a) N M b := by
  have hp : 0<a := by clear * - hc;omega
  have hh : 1≤costeC a := positivo 424738 22 a (by decide) hp
  have he := primero hp hb (by norm_num : (0:ℝ)≤10.42818) (by norm_num)
  rw [show (10.42818:ℝ)+0.00001=10.42819 by norm_num] at he
  refine efectivo he (by clear * - B;unfold freno;omega) hh hs ?_
  intro X hx
  obtain ⟨A,hA,h⟩ := datos.aterriza hb hc ha (hn.trans hx)
  refine h.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro i hi
  obtain ⟨_,hv,_,he⟩ := hA i hi
  exact mem_filter.mpr ⟨mem_range.mpr hv,he⟩

theorem paso_directo (ha : 0<a) :
    Pasa (freno a) (Encuentra 10.42818 a) (Encuentra 10.42819 a) := by
  rintro u z ⟨d,hu,hz,h1,h2,j,hj,k,hk,e⟩ ⟨ha',t,ht,hv⟩
  have hj' := cuenta_reloj u hj
  have hk' := cuenta_reloj z hk
  have h : clk u j ≤ t := by
    by_contra! he
    exact (previo hu (he.trans_le hj')).ne hv.symm
  have hh : a≤z := by
    rcases nulo h1 h2 with he|hd
    · exact ha'.trans_eq he
    exact (previo (i:=0) hz (by omega)).le
  have ht' := mueve hu hz h1 ha le_rfl ha' (nulo h1 h2) (by norm_num) (by norm_num) ht
  rw [show (10.42818:ℝ)+0.00001=10.42819 by norm_num] at ht'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' h
  exact ⟨hh,i+clk z k,le_trans (by omega) ht',(igual_reloj e i).symm.trans hv⟩

theorem directa_natural (datos : Datos) (ho : Odd a) (ha : ¬3 ∣ a) (hp : Piso a)
    (hn : techoP a≤N) :
    N ≤ costeP a * #{x∈range N | Encuentra 10.42818 a x} := by
  obtain ⟨A,hA,h⟩ := datos.visitar ho ha hp hn
  have hl : 3*a ≤ N := (Nat.mul_le_mul_right a ((by decide : 3≤2^2).trans
    (Nat.pow_le_pow_right (by decide) (by decide : 2≤840164)))).trans hn
  refine h.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro i hi
  obtain ⟨hu,hv,_,_,he⟩ := hA i hi
  exact mem_filter.mpr ⟨mem_range.mpr hv,by clear * - hl hu; omega,he⟩

theorem directa (datos : Datos) (ho : Odd a) (ha : ¬3 ∣ a) (hp : Piso a)
    (hn : techoP a≤N) (hs : Hasta (freno a) (costeP a) N M b) :
    N ≤ 2*costeP a*cantidadAP (Encuentra 10.42819 a) N M b :=
  efectivo (paso_directo ho.pos) (by unfold freno;omega) (Nat.mul_pos (Nat.two_pow_pos _) ho.pos) hs
    fun _ hx => directa_natural datos ho ha hp (hn.trans hx)

end
#print axioms primera_corta
#print axioms paso_directo
#print axioms directa_natural
#print axioms directa
end Longitud
