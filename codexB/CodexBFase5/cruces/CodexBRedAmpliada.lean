import CodexBRedPorPrimerCorte
import CodexBCubreHastaVeintiocho

/- Codex B · Se permiten todos los enteros positivos y todos los
   encuentros hasta el primer par fuera de la lista. Toda cadena
   de la ventana de 17 y la red de 14 y 28 conserva ese primer par. -/
namespace CodexBRedAmpliada
open Salidas (T iterar sumar)
open CodexBRedPorPrimerCorte CodexBEnsayoDeCorte CodexBCubreHastaVeintiocho
open CodexBRedDePlazo (toca grupo)
open CodexBRedesEn31483 (union17 primera)
open CodexBRedDeOmar (Misma)
open CodexBTextoDeUves (enlace Pieza)
open CodexBUltimoBrazo (V)
open CodexBEncuentroDieciseis (viajero grande)
attribute [local irreducible] T iterar QuinceMenos.pendientes permite
variable {x y z d r : ℕ} {a : Pieza}

theorem via (h : CodexBNudoDeV.En r x) : viajero x := by
  unfold viajero
  rw [h.2]
  exact h.1

theorem ventana (h : toca 17 x y) : junto permite x y := by
  obtain ⟨p,q,i,f,j,g,e⟩ := h
  exact ⟨_,⟨i,fun k l=>primer_tramo p (by omega),e⟩,
    j,fun k l=>primer_tramo q (by omega),rfl⟩

theorem recibe (p : viajero y) (h : iterar d x=V y)
    (v : ∀ i≤d, permite (iterar i x)) : junto permite x y := by
  refine ⟨iterar 1 y,⟨d+1,fun i l=>v _ (by omega),?_⟩,
    1,fun i f=>primer_tramo p (by omega),rfl⟩
  have a := CodexBNudoDeV.cuatro (CodexBEncuentroDieciseis.en p)
  rw [sumar,h]
  simp only [iterar,T,V]
  split_ifs <;> omega

theorem pieza (h : enlace a x y) : junto permite x y := by
  cases a with
  | una u v =>
    change CodexBDosExcepciones.Cita u v 14 x y at h
    exact recibe (via h.2.1) h.2.2 (fun i l=>primer_tramo (via h.1) (by omega))
  | dos u v =>
    change CodexBNudoCorto.Nudo u v x y at h
    exact recibe (via h.2.1) h.2.2.2 (fun _ l=>largo h l)

theorem anterior (h : Misma x y) : junto permite x y :=
  CodexBRedDeOmar.generada (equivalencia permite) (fun t=>pieza t) h

theorem mixta (h : union17 x y) : junto permite x y := by
  induction h with
  | rel _ _ f => exact f.elim ventana anterior
  | refl => exact (equivalencia permite).refl _
  | symm _ _ _ ih => exact invierte ih
  | trans _ _ _ _ _ a b => exact transitiva a b

theorem final_comun (p : salida permite x z) (h : union17 x y) :
    salida permite y z := (CodexBRedPorPrimerCorte.grupo p).mp (mixta h)

theorem viaja (h : union17 x y) : viajero x ↔ viajero y := by
  have a : ∀ {u v}, Misma u v → (viajero u ↔ viajero v) := by
    intro u v m
    refine CodexBRedDeOmar.generada (E:=fun s t=>viajero s ↔ viajero t)
      ⟨fun _=>Iff.rfl,fun g=>g.symm,fun g f=>g.trans f⟩ ?_ m
    intro b s t e
    cases b with
    | una r k =>
      change CodexBDosExcepciones.Cita r k 14 s t at e
      exact ⟨fun _=>via e.2.1,fun _=>via e.1⟩
    | dos r k =>
      change CodexBNudoCorto.Nudo r k s t at e
      exact ⟨fun _=>via e.2.1,fun _=>via e.1⟩
  induction h with
  | rel _ _ f => exact f.elim (fun e=>⟨fun _=>e.2.1,fun _=>e.1⟩) a
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ b c => exact b.trans c

theorem conserva (p : viajero x) (h : minima permite x) : primera x := by
  intro y g
  have f := grande ((viaja g).mp p)
  exact h _ (by omega) (mixta g)

end CodexBRedAmpliada
#print axioms CodexBRedAmpliada.ventana
#print axioms CodexBRedAmpliada.anterior
#print axioms CodexBRedAmpliada.mixta
#print axioms CodexBRedAmpliada.final_comun
#print axioms CodexBRedAmpliada.conserva
