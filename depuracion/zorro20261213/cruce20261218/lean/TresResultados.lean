import PruebaEstable

/-!
  El programa sobre y separa el ciclo de 1, los otros ciclos y la
  falta de repetición. Las dos primeras respuestas son verificables
  sin tomar límite. La última requiere la ley.
-/
namespace Desfase
open Finset CollatzLocal IgualdadIdentitaria Raices Lector
variable {a b c d e i j k m n r t x y z B D H K M N T : ℕ}
variable {P Q : ℕ → Prop}
def otro (y : ℕ) := repitio y && !unidad y
def abierto (y : ℕ) := !repitio y && !unidad y

theorem certifica (h : otro y) : Futuro.repite y ∧ ¬LlegaA1 y := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨avisa h1,fun hv => by rw [(vuelta h1).mpr hv] at h2;contradiction⟩

theorem responde_uno (h : buena y) : (etiqueta y=1) ↔ unidad y := (toma h).symm

theorem responde_otro (h : buena y) :
    (etiqueta y≠1 ∧ Futuro.repite (etiqueta y)) ↔ otro y := by
  simp only [otro,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,
    suficiente h,toma h]
  tauto

theorem responde_abierto (h : buena y) :
    (¬Futuro.repite (etiqueta y)) ↔ abierto y := by
  have he : etiqueta y=1 → Futuro.repite (etiqueta y) := by
    intro hv
    rw [hv]
    exact ⟨0,3,by decide,rfl⟩
  simp only [abierto,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,
    suficiente h,toma h]
  tauto

open Filter Topology Longitud CollatzLocal.Power
open scoped Classical
noncomputable section
variable {p ε : ℝ}
def otros := ley (fun m => m≠1 ∧ Futuro.repite m)
def abiertos := ley (fun m => ¬ Futuro.repite m)

theorem transfiere (P Q : ℕ → Prop) (h : ∀ y, buena y → (P (etiqueta y) ↔ Q y)) :
    Todas Q (ley P) :=
  Longitud.acerca lector (Longitud.pesos basta crece_doble crece_doble P) h

theorem tres :
    Todas (fun y => unidad y) (atomo 1) ∧ Todas (fun y => otro y) otros ∧
      Todas (fun y => abierto y) abiertos :=
  ⟨transfiere (·=1) _ (fun _ => responde_uno),
    transfiere _ _ (fun _ => responde_otro),transfiere _ _ (fun _ => responde_abierto)⟩

theorem suma : atomo 1+otros+abiertos=1 := by
  have he : atomo 1+otros = ley Futuro.repite := by
    unfold atomo otros
    rw [←sumar (fun _ _ hv hh => hh.1 hv)]
    apply Raices.misma
    intro m _
    by_cases h : m=1
    · rw [h]
      exact ⟨fun _ => ⟨0,3,by decide,rfl⟩, fun _ => .inl rfl⟩
    tauto
  rw [he]
  exact Raices.complemento _

theorem todos_repiten :
    abiertos = 0 ↔ ∀ x, 0<x → Futuro.repite x := by
  rw [abiertos,nula]
  constructor
  · intro h x hx
    obtain ⟨m,hm,hi,_⟩ := existe hx
    exact (misma hi).mpr (not_not.mp (h _ hm))
  exact fun h _ hm hv => hv (h _ hm.1)

theorem sin_otros :
    otros = 0 ↔ ∀ x, 0<x → Futuro.repite x → LlegaA1 x := by
  rw [otros,nula]
  constructor
  · intro h x hx hr
    obtain ⟨m,hm,hi,_⟩ := existe hx
    have he : m=1 := by_contra fun hn => h _ hm ⟨hn,(misma hi).mp hr⟩
    exact (llega_a_1_iff _).mpr (he ▸ hi)
  rintro h _ hm ⟨hn,hr⟩
  exact hn (unico hm uno (identicos_refl _) ((llega_a_1_iff _).mp (h _ hm.1 hr)))

#print axioms certifica
#print axioms tres
#print axioms suma
#print axioms todos_repiten
#print axioms sin_otros
end
end Desfase
