import DosPerfiles

/-!
  También se puede clasificar un origen sin buscar su socio. El
  resultado de ese programa directo se conjuga después con la etiqueta.
-/
namespace Desfase
open Finset CollatzLocal IgualdadIdentitaria Raices Lector
variable {a b c d e i j k m n r t x y z B D H K M N T : ℕ}
variable {P Q : ℕ → Prop}

def tope (y : ℕ) := largo y + doble y + 1
def unidad (y : ℕ) := decide (1∈Encuentros.ruta y (tope y))
def repitio (y : ℕ) : Bool :=
  (List.range (tope y+1)).any fun j =>
    (List.range j).any fun i => camino i y == camino j y

theorem misma (h : Identicos y x) : Futuro.repite y ↔ Futuro.repite x := by
  rw [Futuro.alguna,Futuro.alguna]
  exact ⟨fun ⟨b,hb,he⟩ => ⟨b,hb,identicos_trans (identicos_symm h) he⟩,
    fun ⟨b,hb,he⟩ => ⟨b,hb,identicos_trans h he⟩⟩

theorem alrededor : repitio y ↔ visto y (tope y) := by
  simp only [repitio,List.any_eq_true,List.mem_range,Nat.lt_succ_iff,beq_iff_eq,reloj,visto]
  exact ⟨fun ⟨j,hj,i,hi,he⟩ => ⟨i,j,hi,hj,he⟩,
    fun ⟨i,j,hi,hj,he⟩ => ⟨j,hj,i,hi,he⟩⟩

theorem avisa (h : repitio y) : Futuro.repite y := repite (alrededor.mp h)

theorem transmite (hv : visto x d) (he : collatz^[i] y=collatz^[j] x) (hj : j≤d) :
    visto y (i+d+1) := by
  obtain ⟨s,hs,hb,h⟩ := recorta hv (k:=j+d+1) (by omega) hj
  exact ⟨i+(s-j),i+(j+d+1-j),by omega,by omega,
    (prolonga he hs).trans (h.trans (prolonga he (k:=j+d+1) (by omega)).symm)⟩

theorem suficiente (h : buena y) : repitio y ↔ Futuro.repite (etiqueta y) := by
  refine ⟨fun e => (misma h.1.2).mp (avisa e),fun hv => ?_⟩
  obtain ⟨i,hi,j,hj,he⟩ := cita h
  obtain ⟨u,v,hu,hv',he'⟩ := transmite (h.2.2 h.1 hv) he hj
  exact alrededor.mpr ⟨u,v,hu,by unfold tope;omega,he'⟩

theorem alcanza (h : unidad y) : LlegaA1 y := by
  obtain ⟨i,_,hi⟩ := Encuentros.esta.mp (of_decide_eq_true h)
  exact ⟨i,by rwa [reloj]⟩

theorem vuelta (h : repitio y) : unidad y ↔ LlegaA1 y := by
  refine ⟨alcanza,?_⟩
  rintro ⟨k,hk⟩
  rw [reloj] at hk
  apply decide_eq_true
  apply Encuentros.esta.mpr
  rcases le_total k (tope y) with e|e
  · exact ⟨k,e,hk⟩
  obtain ⟨s,_,hs,he⟩ := recorta (alrededor.mp h) e (Nat.zero_le _)
  exact ⟨s,by simpa using hs,he.trans hk⟩

theorem toma (h : buena y) : unidad y ↔ etiqueta y=1 := by
  have he : LlegaA1 y ↔ etiqueta y=1 :=
    ⟨fun hi => unico h.1.1 uno h.1.2 ((llega_a_1_iff _).mp hi),
      fun hi => (llega_a_1_iff _).mpr (hi ▸ h.1.2)⟩
  refine ⟨fun hv => he.mp (alcanza hv),fun hi => ?_⟩
  have hr := (suficiente h).mpr (by rw [hi];exact ⟨0,3,by decide,rfl⟩)
  exact (vuelta hr).mpr (he.mpr hi)

#print axioms misma
#print axioms avisa
#print axioms transmite
#print axioms suficiente
#print axioms alcanza
#print axioms vuelta
#print axioms toma
end Desfase
