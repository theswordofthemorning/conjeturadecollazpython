import TodasLargas

/-!
  Visitas en la peor subfamilia y signo de cada uno de los 6800 pesos.
  La separación entre peso nulo y positivo existe. Su tamaño se desconoce.
-/
namespace Longitud
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open Salidas Reinicios
open scoped Classical
noncomputable section
variable {p q : Pt} {x P : ℝ} {n j a b w r k N m t : ℕ}
variable {C i d u z : ℕ} {U V F : ℕ → Prop}
open Auditoria Filter Topology
open CollatzLocal CollatzLocal.Descent CollatzLocal.Narrow.TailDensity
open CollatzLocal.Power
local notation "ℓ" => Ritmo.rango
variable {L M : ℕ} {ρ ε π : ℝ}
open Raices IgualdadIdentitaria Lector
variable {A B D : ℕ → ℕ}

theorem piso (h : Todas F π) (hl : ρ<π) :
    ∃ L : ℕ, 0<L ∧ ∀ᶠ N in atTop, ∀ M b, 0<M → M≤2^bits L N → b≤2^bits L N →
      ρ < mide F N M b := by
  obtain ⟨L,hL,hg⟩ := h _ (sub_pos.mpr hl)
  refine ⟨L,hL,?_⟩
  filter_upwards [hg] with N hn
  intro M b hM hu hb
  linarith only [(abs_lt.mp (hn M b hM hu hb)).1]

theorem cruce (hn : 19+n≤640) (hf : Record.Fraction (19+n) ρ) :
    (∃ v, ρ<v ∧ Todas (Record.Enters (19+n)) v) ∧
    (∃ v, ρ<v ∧ Todas (Letras.Reunidos n) v) := by
  obtain ⟨p,hp,hu⟩ := Letras.todos hf
  obtain ⟨q,hq,hv⟩ := Raices.masa hf
  rw [Letras.conserva_masa]
  exact ⟨⟨p,hp,progresiones (M:=2^640) (Record.stable_enters hn) hu⟩,
    ⟨q,hq,por_clase (estable _) hv⟩⟩

theorem simultaneo (hn : 19+n≤640) (hf : Record.Fraction (19+n) ρ) :
    ∃ L : ℕ, 0<L ∧ ∀ᶠ N in atTop, ∀ M b, 0<M → M≤2^bits L N → b≤2^bits L N →
      ρ < mide (Record.Enters (19+n)) N M b ∧ ρ < mide (Letras.Reunidos n) N M b := by
  obtain ⟨⟨_,hp,hu⟩,⟨_,hq,hv⟩⟩ := cruce hn hf
  have h1 := (uniforme.mp hu).eventually (lt_mem_nhds hp)
  have h2 := (uniforme.mp hv).eventually (lt_mem_nhds hq)
  exact concreta (h1.and h2)

theorem todas547 :
    ∃ L : ℕ, 0<L ∧ ∀ᶠ N in atTop, ∀ M b, 0<M → M≤2^bits L N → b≤2^bits L N →
      999021760/1000000000 < mide (Record.Enters 547) N M b ∧
      999021760/1000000000 < mide (Letras.Reunidos 528) N M b :=
  simultaneo (n:=528) (by decide) Capas.Energia.visita547

theorem todas640 :
    ∃ L : ℕ, 0<L ∧ ∀ᶠ N in atTop, ∀ M b, 0<M → M≤2^bits L N → b≤2^bits L N →
      999842924/1000000000 < mide (Record.Enters 640) N M b ∧
      999842924/1000000000 < mide (Letras.Reunidos 621) N M b :=
  simultaneo (n:=621) (by decide) Capas.Energia.visita640

theorem margen (s : Finset ℕ) : ∃ δ : ℝ, 0<δ ∧ ∀ r ∈ s, carga r = 0 ∨ 4*δ ≤ carga r := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert r s _ ih =>
    obtain ⟨δ,hd,hh⟩ := ih
    rcases eq_or_lt_of_le (show 0 ≤ carga r from no_neg _) with e|e
    · refine ⟨δ,hd,?_⟩
      intro p hp
      rcases mem_insert.mp hp with rfl|h
      · exact .inl e.symm
      exact hh _ h
    refine ⟨min δ (carga r/4),by positivity,?_⟩
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact .inr (by linarith only [min_le_right δ (carga p/4)])
    exact (hh _ h).imp_right fun hp => by linarith only [hp,min_le_left δ (carga r/4)]

def lecturaPadre (r : ℕ) (x : ℕ) := respuesta Lector.largo doble doble x % MF = r

theorem separacion :
    ∃ δ : ℝ, 0<δ ∧ ∃ L : ℕ, 0<L ∧ ∀ᶠ N in atTop, ∀ M b, 0<M → M≤2^bits L N → b≤2^bits L N →
      ∀ r ∈ padres, (Retira MF r → mide (lecturaPadre r) N M b < δ) ∧
        (¬ Retira MF r → 3*δ < mide (lecturaPadre r) N M b) := by
  obtain ⟨δ,hd,hh⟩ := margen padres
  obtain ⟨L,hL,h⟩ := total basta crece_doble crece_doble hd
  refine ⟨δ,hd,L,hL,?_⟩
  filter_upwards [h] with N hn
  intro M b hM h1 hb r hr
  have hu : |mide (lecturaPadre r) N M b - carga r| < δ :=
    hn M b hM h1 hb (fun x => x%MF=r)
  rw [abs_lt] at hu
  rw [←retira hr]
  constructor
  · intro he
    linarith only [he,hu.2]
  · intro he
    linarith only [(hh r hr).resolve_left he,hu.1]

end
#print axioms piso
#print axioms cruce
#print axioms simultaneo
#print axioms todas547
#print axioms todas640
#print axioms margen
#print axioms separacion
end Longitud
