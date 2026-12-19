import HijoSuperior

/-!
  El primer nivel que rompe un bloque de color entrega un test libre
  del color. Toda forma previa se reúne con el origen en la progresión
  binaria entera. La punta se mantiene aparte en ambos relojes.
-/
namespace CapasAltas
open Finset Filter Topology CollatzLocal CollatzLocal.Descent CollatzLocal.Narrow.TailDensity
open Auditoria Auditoria.Arbol Fuse Fuse.Linear TresPistas
open scoped Classical
noncomputable section
variable {m u h k n a b j D x : ℕ} {F : ℕ → Prop} {p q : Pt} {s : SetP} {δ : ℝ}
local notation "ℓ" => Ritmo.rango
variable {L : ℕ}
variable (R : Tabla)
open Escalas RelojesLibres

def cima (u j : ℕ) := punta (altura R u) j

structure Prueba (u j : ℕ) : Prop where
  pos : 0<u
  ultima : sale (altura R u) (largo R u) j
  unidos : ∀ p, bloque R u p → Familia (ℓ u) u (0,0) p
  separados : ∀ p, bloque R u p → Aparta u p (cima R u j)
  dos : TresPistas.dos (Escalas.lista u) (ℓ u) u
  reloj : Temprano (margenLista u) u (ℓ u+1)
  perfiles : ∀ p ∈ Escalas.lista u,
    Power.Passage (2^(120*Escalas.paso u)) (lift p u) (margenLista u)
  acuerdo : ∀ p ∈ Escalas.lista u, ∀ q ∈ Escalas.lista u,
    ∀ k, Temprano (margenLista u) u (k+1) → Acuerdo k u p q

def Cerro (F : ℕ → Prop) (u : ℕ) :=
  vale R F u ∧ Particion F u ∧ ∃ j, Prueba R u j ∧ ¬ F (lift (cima R u j) u)

theorem centra (hf : After m F) (hu : Regular u) (hm : m ≤ cota u) (hi : 0 < fase u)
    (hc : rompe R F u) : Cerro R F u := by
  obtain ⟨hv,j,hj,he⟩ := hc
  have h0 := base R u
  have h1 := quedan R h0
  have h2 := entran R hi hj
  have hh : actividad F u := ⟨_,h1,_,h2,fun h => he (h.mp (hv _ h0))⟩
  have ht := hu.particion hf hm hh
  refine ⟨hv,ht,j,⟨hu.pos,hj,?_,?_,hu.dos,hu.inicio,
    fun _ hp => hu.prueba hp,fun _ hp _ hq _ hk => hu.doble hp hq hk⟩,he⟩
  · intro p hp
    exact (ht _ h1 p (quedan R hp)).mp ⟨fun _ => hv _ hp,fun _ => hv _ h0⟩
  intro p hp
  exact hu.aparta hf hm (quedan R hp) h2 (fun h => he (h.mp (hv _ hp)))

theorem cima_infinita (hf : After m F) (hp : Ceiling.CommonDensity F δ)
    (h1 : 0<δ) (h2 : δ<1) : ¬ Summable (costeQ (Cerro R F)) := by
  intro hs
  apply divergencia R hf hp h1 h2
  refine RelojesLibres.eventual ?_ (Fibras.serie_union hs generales)
  filter_upwards [crece_cota.eventually (eventually_ge_atTop m),
    crece_fase.eventually (eventually_gt_atTop 0)] with u hm he
  intro hh
  exact or_iff_not_imp_right.mpr (fun h => centra R hf (not_not.mp h) hm he hh)

theorem direcciones (hf : After m F) (hp : Ceiling.CommonDensity F δ)
    (h1 : 0<δ) (h2 : δ<1) :
    ¬ Summable (costeQ (Cerro R F)) ∧ ¬ Summable (costeQ (Cerro R (fun n => ¬F n))) :=
  ⟨cima_infinita R hf hp h1 h2,cima_infinita R (fun n hn => not_congr (hf n hn))
    (negativa hp) (by linarith) (by linarith)⟩

end
#print axioms centra
#print axioms cima_infinita
#print axioms direcciones
end CapasAltas
