/- Las familias aritméticas son realizables mediante visitantes derechos. -/
import FamiliasDesvio
namespace LlegadasDesvio
open Salidas ProgresionesVisitante FamiliasDesvio RachaDerecha

theorem veintidos {k A : Nat} (u : Veintidos k A) :
    Sitio k A ∧ iterar 22 A=3*(81*k+20)+1 := by
  obtain ⟨t,rfl,rfl⟩ := u
  refine ⟨Or.inr ⟨_,?_,rfl⟩,?_⟩
  · omega
  have e := traslacion 81 20 22 3363195 t
  rw [show (fila 81 20 22 3363195).a=1162261467 by decide,
      show (fila 81 20 22 3363195).b=931957306 by decide,Nat.add_comm (_*t) 3363195] at e
  rw [e]; omega

theorem veintitres {k A : Nat} (u : Veintitres k A) :
    Sitio k A ∧ iterar 23 A=3*(81*k+20)+1 := by
  obtain ⟨t,rfl,rfl⟩ := u
  refine ⟨Or.inr ⟨_,?_,rfl⟩,?_⟩
  · omega
  have e := traslacion 81 20 23 7420283 t
  rw [show (fila 81 20 23 7420283).a=3486784401 by decide,
      show (fila 81 20 23 7420283).b=3084293356 by decide,Nat.add_comm (_*t) 7420283] at e
  rw [e]; omega

theorem veintiocho {k A : Nat} (u : Veintiocho k A) :
    Sitio k A ∧ iterar 28 A=9*(81*k+20)+5 := by
  rcases u with ⟨t,rfl,rfl⟩|⟨t,rfl,rfl⟩
  · refine ⟨Or.inr ⟨_,?_,rfl⟩,?_⟩
    · omega
    have e := traslacion 81 20 28 493947 t
    rw [show (fila 81 20 28 493947).a=282429536481 by decide,
        show (fila 81 20 28 493947).b=519697724 by decide,Nat.add_comm (_*t) 493947] at e
    rw [e]; omega
  refine ⟨Or.inr ⟨_,?_,rfl⟩,?_⟩
  · omega
  have e := traslacion 81 20 28 142870907 t
  rw [show (fila 81 20 28 142870907).a=282429536481 by decide,
      show (fila 81 20 28 142870907).b=150319055147 by decide,
      Nat.add_comm (_*t) 142870907] at e
  rw [e]; omega

#print axioms veintidos
#print axioms veintitres
#print axioms veintiocho
end LlegadasDesvio
