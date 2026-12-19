import TernasFisicas
import FilaBanda

/-!
  A una fracción fija de la longitud binaria queda un máximo de dos
  estados entre los miembros de cualquier lista afín fija, salvo un
  conjunto de peso armónico finito. Las progresiones quedan enteras.
-/
namespace TresPistas
open Fuse Fuse.Linear Finset Auditoria Fibras
open scoped Classical
variable {m k x : ℕ} {P : ℕ → ℕ → Prop}

theorem finita {α : Type} {B : α → ℕ → Prop} (s : Finset α)
    (h : ∀ p, Summable (costeQ (B p))) :
    Summable (costeQ (fun x => ∃ p ∈ s, B p x)) := by
  induction s using Finset.induction_on with
  | empty =>
    unfold costeQ
    simp
  | @insert p s hp ih =>
    refine suma_subconjunto ?_ (serie_union (h p) ih)
    rintro x ⟨q,hq,hx⟩
    rcases mem_insert.mp hq with e|e
    · exact .inl (e ▸ hx)
    exact .inr ⟨q,e,hx⟩

def dos (s : Finset Pt) (k x : ℕ) :=
  (s.image (walk k x)).card ≤ 2

theorem tres_mem {s : Finset Pt} (h : ¬dos s k x) :
    ∃ p ∈ s, ∃ q ∈ s, ∃ r ∈ s, sinPar p q r k x := by
  have he : 2 < (s.image (walk k x)).card := not_le.mp h
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (s.image (walk k x)).card)
  have h1 : ((s.image (walk k x)).erase a).card > 1 := by rw [card_erase_of_mem ha]; omega
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((s.image (walk k x)).erase a).card by omega)
  have h2 : (((s.image (walk k x)).erase a).erase b).card > 0 := by
    rw [card_erase_of_mem hb]; omega
  obtain ⟨c,hc⟩ := card_pos.mp h2
  obtain ⟨hcb,hc'⟩ := mem_erase.mp hc
  obtain ⟨hca,hc''⟩ := mem_erase.mp hc'
  obtain ⟨hba,hb'⟩ := mem_erase.mp hb
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hb'
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hc''
  exact ⟨p,hp,q,hq,r,hr,hba.symm,hcb.symm,hca⟩

theorem dos_estados (hm : 0<m) (s : Finset Pt) :
    Summable (costeQ (fun x => ¬ dos s (plazo m x) x)) :=
  suma_subconjunto (fun _ h => tres_mem h)
    (finita s fun p => finita s fun q => finita s fun r => ternas hm p q r)

theorem dos_cubren {s : Finset Pt} {p q : Pt} (hd : dos s k x)
    (hp : p ∈ s) (hq : q ∈ s) (he : ¬juntas k x p q) (r : Pt) (hr : r ∈ s) :
    juntas k x r p ∨ juntas k x r q := by
  by_contra! h
  let X := ({walk k x r,walk k x p,walk k x q} : Finset Pt)
  have ha : X ⊆ s.image (walk k x) := by
    intro v hv
    simp only [X,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact mem_image_of_mem _ hr
    · exact mem_image_of_mem _ hp
    exact mem_image_of_mem _ hq
  have hb := (card_le_card ha).trans hd
  have h1 : walk k x r ∉ ({walk k x p,walk k x q} : Finset Pt) := by
    simpa [juntas] using h
  have h2 : walk k x p ∉ ({walk k x q} : Finset Pt) := by simpa [juntas] using he
  simp only [X,card_insert_of_notMem h1,card_insert_of_notMem h2,card_singleton] at hb
  omega

def Ventana (s : Finset Pt) (p q : Pt) (k x : ℕ) :=
  ∀ r ∈ s, Familia k x r p ∨ Familia k x r q

theorem ventana (hm : 0<m) (s : Finset Pt) (p q : Pt) :
    Summable (costeQ (fun x =>
      ¬juntas (plazo m x) x p q ∧ ¬ Ventana s p q (plazo m x) x)) := by
  refine suma_subconjunto ?_ (dos_estados hm (insert p (insert q s)))
  rintro x ⟨he,hn⟩ hd
  apply hn
  intro r hr
  exact (dos_cubren hd (by simp) (by simp) he r (by simp [hr])).imp certifica certifica

#print axioms finita
#print axioms dos_estados
#print axioms dos_cubren
#print axioms ventana
end TresPistas
