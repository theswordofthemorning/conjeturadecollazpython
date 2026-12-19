import UnidadCorta

/-!
  Reutilizar un solo presupuesto para TODOS los mínimos menores o iguales
  que X. Se quita el segmento inicial que aún podría tener relojes cortos.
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

theorem Hasta.mono {A D : ℕ} (h : Hasta C H N M b) (ha : A≤C) (hd : D≤H) :
    Hasta A D N M b := by
  obtain ⟨hN,hM,n,hn,h1,hb,he⟩ := h
  refine ⟨hN,hM,n,hn,h1,hb,le_trans ?_ he⟩
  unfold grado
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hd) _))

theorem corta {G : ℕ → Prop} (hM : 0<M)
    (hv : ∀ u, G u → T≤u → V u) :
    cantidadAP G N M b ≤ T+cantidadAP V N M b := by
  refine le_trans (b:=#(range T ∪ (range N).filter (fun i => V (M*i+b))))
    (card_le_card ?_) ((card_union_le ..).trans_eq (by rw [card_range];rfl))
  intro i hi
  obtain ⟨h,hg⟩ := mem_filter.mp hi
  rcases lt_or_ge i T with e|e
  · exact mem_union_left _ (mem_range.mpr e)
  exact mem_union_right _ (mem_filter.mpr ⟨h,hv _ hg
    (e.trans ((Nat.le_mul_of_pos_left _ hM).trans (Nat.le_add_right ..)))⟩)

theorem mitad {A E : ℕ} (hN : 4*H*T ≤ N) (h : N ≤ 2*H*A) (he : A≤T+E) :
    N ≤ 4*H*E := by
  linarith only [hN,h,Nat.mul_le_mul_left H he]

def Cupo (X N M b : ℕ) : Prop :=
  techo (2*X) ≤ N ∧ Hasta (freno (2*X)) (precio_sitio (2*X)) N M b ∧
    4*precio_sitio (2*X)*2^(4*X) ≤ N

theorem techo_mono : Monotone techo := fun _ _ h =>
  Nat.mul_le_mul_left (2^4269617743) (Nat.mul_le_mul_left 22 h)

theorem sitio_mono : Monotone precio_sitio := fun _ _ h =>
  Nat.mul_le_mul_left (2^3746232315) (Nat.mul_le_mul_left 22 h)

theorem freno_mono : Monotone freno := fun _ _ h =>
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.log_mono_right h) _) _

theorem Cupo.visible (h : Cupo X N M b) (ha : a≤2*X) (hp : 0<a) (he : ¬3 ∣ a)
    (hv : ∀ z, Entra 10.42819 a a z → 2^(4*X) ≤ z → V z) :
    N ≤ 4*precio_sitio (2*X)*cantidadAP V N M b := by
  obtain ⟨hn,hs,hd⟩ := h
  have hr : a<2*a := by clear * - hp;omega
  have hu := inicial le_rfl hr he ((techo_mono ha).trans hn)
    (hs.mono (freno_mono ha) (sitio_mono ha))
  have ht := hu.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (sitio_mono ha)))
  exact mitad hd ht (corta hs.2.1 hv)

end
#print axioms Hasta.mono
#print axioms corta
#print axioms mitad
#print axioms Cupo.visible
end Longitud
