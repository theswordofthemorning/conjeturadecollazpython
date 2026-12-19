import DesfaseClase

/-!
  Un único conjunto de muestras buenas controla todas las fechas de
  todas las preguntas al lector. La cota de repetición puede depender
  del subconjunto finito de mínimos en que se aterriza.
-/
namespace Desfase
open Finset CollatzLocal IgualdadIdentitaria Raices Lector
variable {a b c d e i j k m n r t x y z B D H K M N T : ℕ}
variable {P Q : ℕ → Prop}

def etiqueta := respuesta largo doble doble
def nada (y : ℕ) := respuesta breve doble doble y=0
def correcto (y : ℕ) := Minimo (etiqueta y) ∧ Identicos y (etiqueta y)
def espera (y : ℕ) :=
  correcto y → Futuro.repite (etiqueta y) → visto (etiqueta y) (doble y)
def buena (y : ℕ) := correcto y ∧ nada y ∧ espera y

theorem visible {x : ℕ} (h : Futuro.repite x) : ∃ d, visto x d := by
  obtain ⟨i,j,h,he⟩ := h
  exact ⟨j,i,j,h,le_rfl,he⟩

theorem comun (H : ℕ) : ∃ L, ∀ m<H, Futuro.repite m → ∀ d≥L, visto m d := by
  have h (m : ℕ) : ∃ L, Futuro.repite m → ∀ d≥L, visto m d := by
    by_cases hv : Futuro.repite m
    · obtain ⟨i,j,hi,he⟩ := hv
      exact ⟨j,fun _ _ h => ⟨i,j,hi,h,he⟩⟩
    exact ⟨0,fun h => (hv h).elim⟩
  choose f hf using h
  exact ⟨(range H).sup f,fun m hm he d hd => hf m he d
    ((le_sup (f:=f) (mem_range.mpr hm)).trans hd)⟩

open Filter Topology Longitud CollatzLocal.Power
open scoped Classical
noncomputable section
variable {p ε : ℝ}

theorem muestra : Todas espera 1 := by
  apply perfil (by norm_num : (0:ℝ)<1)
  refine Eventually.of_forall fun j => ?_
  obtain ⟨L,hL⟩ := comun (2^(312*j))
  filter_upwards [crece_doble.eventually (eventually_ge_atTop L),eventually_gt_atTop 0]
    with y hl hp
  rintro ⟨t,ht,_⟩ ⟨hm,hy⟩ hv
  apply hL _ (_root_.lt_of_le_of_lt _ ht) hv _ hl
  exact hm.2 _ (positivo_c hp t) (identicos_trans (identicos_symm hy) (identicos.mpr ⟨t,0,rfl⟩))

theorem ambas (hp : Todas P 1) (hq : Todas Q 1) : Todas (fun y => P y ∧ Q y) 1 :=
  Longitud.acerca hp hq (fun _ h => ⟨fun g => ⟨h,g⟩,And.right⟩)

theorem lector : Todas buena 1 :=
  ambas (P:=correcto) (Longitud.tarde basta crece_doble crece_doble)
    (ambas (P:=nada) (Longitud.pronto antes) muestra)

#print axioms comun
#print axioms muestra
#print axioms lector
end
end Desfase
