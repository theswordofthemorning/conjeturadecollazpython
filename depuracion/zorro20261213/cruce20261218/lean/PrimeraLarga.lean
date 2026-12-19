import AlturaReloj

/-! La primera entrada en [1,B] se prescribe incluso en muestras
  de progresiones con módulo grande. Se conservan todos los índices previos. -/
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

def Entra (ρ : ℝ) (B a z : ℕ) :=
  ∃ t, FirstAt B a z t ∧ t ≤ ⌊ρ * Real.log ((z:ℝ)/a)⌋₊

theorem desplaza (hu : 2^(freno B*d)≤u) (hz : 2^(freno B*d)≤z)
    (hj : j≤d) (hk : k≤d) (e : iterar j u=iterar k z)
    (hb : a≤B) (ht : FirstAt B a u t) :
    ∃ s≤t+2*d, FirstAt B a z s := by
  have hj' := cuenta_reloj u hj
  have hk' := cuenta_reloj z hk
  have h : clk u j ≤ t := by
    by_contra! he
    exact (previo hu (he.trans_le hj')).not_ge (ht.1.le.trans hb)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' h
  refine ⟨i+clk z k,by omega,(igual_reloj e i).symm.trans ht.1,?_⟩
  intro l hl
  rcases lt_or_ge l (clk z k) with h1|h1
  · exact previo hz (h1.trans_le hk')
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h1
  rw [←igual_reloj e m]
  exact ht.2 _ (by omega)

theorem nulo (h1 : u≤2^d*z) (h2 : z≤2^d*u) : u=z ∨ 0<d := by
  cases d
  · simp at h1 h2
    exact .inl (Nat.le_antisymm h1 h2)
  · exact .inr (Nat.succ_pos _)

theorem primero (ha : 0<a) (hb : a≤B) (hr : 0≤ρ) (he : ρ≤11) :
    Pasa (freno B) (Entra ρ B a) (Entra (ρ+0.00001) B a) := by
  rintro u z ⟨d,hu,hz,h1,h2,j,hj,k,hk,e⟩ ⟨t,ht,hv⟩
  obtain ⟨s,hs,hw⟩ := desplaza hu hz hj hk e hb ht
  exact ⟨s,hw,hs.trans (mueve hu hz h1 ha hb (ht.start hb) (nulo h1 h2) hr he hv)⟩

def techo (a : ℕ) := 2^(4269617743:ℕ)*(22*a)
def precio_sitio (a : ℕ) := 2^(3746232315:ℕ)*(22*a)

theorem primera_masa (hb : a≤B) (hc : B<2*a) (ha : ¬ 3 ∣ a) (hn : techo a ≤ N) :
    N ≤ precio_sitio a * #{i ∈ range N | Entra 10.42818 B a i} := by
  obtain ⟨A,hA,h⟩ := fast_landing hb hc ha hn
  refine h.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro i hi
  obtain ⟨_,hv,_,he⟩ := hA i hi
  exact mem_filter.mpr ⟨mem_range.mpr hv,he⟩

theorem positivo (e c a : ℕ) (hc : 0<c) (ha : 0<a) : 1≤2^e*(c*a) :=
  Nat.mul_pos (Nat.two_pow_pos e) (Nat.mul_pos hc ha)

theorem inicial (hb : a≤B) (hc : B<2*a) (ha : ¬ 3 ∣ a)
    (hn : techo a ≤ N) (hs : Hasta (freno B) (precio_sitio a) N M b) :
    N ≤ 2*precio_sitio a*cantidadAP (Entra 10.42819 B a) N M b := by
  have hp : 0<a := by clear * - hc; omega
  have hh : 1≤precio_sitio a := positivo 3746232315 22 a (by decide) hp
  have he := primero hp hb (by norm_num : (0:ℝ)≤10.42818) (by norm_num)
  rw [show (10.42818:ℝ)+0.00001=10.42819 by norm_num] at he
  exact efectivo he (by clear * - B;unfold freno;omega) hh hs fun X hx => primera_masa hb hc ha (hn.trans hx)

end
#print axioms desplaza
#print axioms primero
#print axioms primera_masa
#print axioms inicial
end Longitud
