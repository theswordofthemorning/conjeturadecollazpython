import NexoPerfil
import LectorMovil

/-! Filtro común para todas las progresiones y todas las preguntas al lector. -/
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
open Raices IgualdadIdentitaria Lector
variable {A B D : ℕ → ℕ}

structure Muestra where
  N : ℕ
  M : ℕ
  b : ℕ

def Muestra.valor (s : Muestra) (i : ℕ) := s.M*i+s.b

def muestras : Filter Muestra where
  sets := {S | ∃ L : ℕ, 0<L ∧ ∀ᶠ N in atTop, ∀ M b, 0<M → M≤2^bits L N → b≤2^bits L N →
    (⟨N,M,b⟩ : Muestra) ∈ S}
  univ_sets := ⟨1,by decide,Eventually.of_forall fun _ _ _ _ _ _ => trivial⟩
  sets_of_superset := by
    rintro S T ⟨L,hL,h⟩ hST
    refine ⟨L,hL,?_⟩
    filter_upwards [h] with N hn
    exact fun M b hp hm hb => hST (hn M b hp hm hb)
  inter_sets := by
    rintro S T ⟨l,hl,h⟩ ⟨j,hj,g⟩
    refine ⟨max l j,by omega,?_⟩
    filter_upwards [h,g] with N hu hv
    have h1 : 2^bits (max l j) N ≤ 2^bits l N :=
      Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left (le_max_left ..) hl)
    have h2 : 2^bits (max l j) N ≤ 2^bits j N :=
      Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left (le_max_right ..) hj)
    intro M b hp hm hb
    exact ⟨hu M b hp (hm.trans h1) (hb.trans h1),hv M b hp (hm.trans h2) (hb.trans h2)⟩

def tasa (F : ℕ → Prop) (s : Muestra) := mide F s.N s.M s.b

theorem uniforme : Todas F π ↔ Tendsto (tasa F) muestras (𝓝 π) := by
  rw [Metric.tendsto_nhds]
  simp only [Real.dist_eq]
  rfl

theorem longitud : ∀ᶠ s in muestras, 0<s.N :=
  ⟨1,by decide,(eventually_gt_atTop (0:ℕ)).mono fun _ hn _ _ _ _ _ => hn⟩

theorem acerca {P : ℕ → Prop} (hp : Todas P 1) (hu : Todas U π)
    (he : ∀ x, P x → (U x ↔ V x)) : Todas V π := by
  have hz : Tendsto (tasa (fun x => ¬P x)) muestras (𝓝 0) := by
    have h := (uniforme.mp hp).const_sub 1
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [longitud] with s hs
    exact (Seleccion.complemento (fun i => P (s.valor i)) hs).symm
  have h1 := (uniforme.mp hu).sub hz
  have h2 := (uniforme.mp hu).add hz
  rw [sub_zero] at h1
  rw [add_zero] at h2
  refine uniforme.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_)
  · exact Eventually.of_forall fun s =>
      sub_le_comm.mp (abs_sub_le_iff.mp (cerca he s.M s.b s.N)).1
  · exact Eventually.of_forall fun s =>
      sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (cerca he s.M s.b s.N)).2

theorem tarde (ha : Superior A) (hb : Tendsto B atTop atTop) (hd : Tendsto D atTop atTop) :
    Todas (fun x => Acierta x (A x) (B x) (D x)) 1 := by
  obtain ⟨_,he,h⟩ := Seleccion.con_tiempo ha hb hd
  exact perfil he h

theorem pronto (ha : Inferior A B D) :
    Todas (fun x => respuesta A B D x = 0) 1 := by
  obtain ⟨_,he,h⟩ := Seleccion.sin_tiempo ha
  exact perfil he h

theorem pesos (ha : Superior A) (hb : Tendsto B atTop atTop) (hd : Tendsto D atTop atTop)
    (F : ℕ → Prop) : Todas (fun x => F (respuesta A B D x)) (ley F) :=
  acerca (tarde ha hb hd) (por_clase (color_estable F) (Raices.limite F))
    fun _ h => mismos F h

theorem concreta {P : Muestra → Prop} (h : ∀ᶠ s in muestras, P s) :
    ∃ L : ℕ, 0<L ∧ ∀ᶠ N in atTop, ∀ M b, 0<M → M≤2^bits L N → b≤2^bits L N →
      P ⟨N,M,b⟩ := h

theorem total (ha : Superior A) (hb : Tendsto B atTop atTop) (hd : Tendsto D atTop atTop)
    (he : 0<ε) : ∃ L : ℕ, 0<L ∧ ∀ᶠ N in atTop, ∀ M b, 0<M → M≤2^bits L N → b≤2^bits L N →
      ∀ F : ℕ → Prop, |mide (fun x => F (respuesta A B D x)) N M b - ley F| < ε := by
  let f (s : Muestra) (i : ℕ) := respuesta A B D (s.valor i)
  have h (F : ℕ → Prop) : Tendsto (fun s => medida Muestra.N f s F) muestras (𝓝 (ley F)) := by
    simpa only [medida,f,tasa,mide,Muestra.valor] using! uniforme.mp (pesos ha hb hd F)
  have hv := concreta (Lector.variacion h he)
  simpa only [medida,f,Muestra.valor,mide] using! hv

end
#print axioms uniforme
#print axioms longitud
#print axioms acerca
#print axioms tarde
#print axioms pronto
#print axioms pesos
#print axioms total
end Longitud
