/- Cuánto cuesta elegir un índice de Y en lugar de un vecino arbitrario. -/
import MargenCiclo
namespace SeparacionP
open Salidas TresUnos SieteRelojes PositivasP PruebaM

def lista (D x m k : Nat) := ∃ j : Fin D,
  let d := j.val+1
  posible k (iterar m x) (iterar m (destino x d)) (peso m x) (peso m (destino x d)+2*d)=true

def Corte (D x m k : Nat) := ¬lista D x m k ∧ lista D x m (k+1)
instance (D x m k : Nat) : Decidable (Corte D x m k) := by
  unfold Corte lista
  infer_instance

set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

theorem parUno : Corte 1 (Y 12) 872 39 := by decide +kernel
theorem imparUno : Corte 1 (Y 12) 873 40 := by decide +kernel
#print axioms parUno
#print axioms imparUno


theorem bajar {k a b p q v t : Nat} (h : Alineado k a b p q (v+2^k*t)) :
    Alineado k a b p q v := by
  unfold Alineado at h
  dsimp only at h
  rw [Nat.mul_add,Nat.mul_add (3^q),←Nat.add_assoc,←Nat.add_assoc b,
    Nat.mul_left_comm (3^p) (2^k),Nat.mul_left_comm (3^q) (2^k),
    trasladar,trasladar, Transporte.peso_correr,Transporte.peso_correr,
    ←Nat.mul_assoc (3^_) (3^p),←Nat.mul_assoc (3^_) (3^q),
    ←Nat.pow_add,←Nat.pow_add] at h
  obtain ⟨he,hp⟩ := h
  rw [hp] at he
  exact ⟨Nat.add_right_cancel he,hp⟩

theorem escoger {k a b p q C : Nat} (hc : C%2=1) (h : posible k a b p q=true) :
    ∃ w, w<2^k ∧ ∀ t, Alineado k a b p q (C*(w+2^k*t)) := by
  obtain ⟨v,hv⟩ := (exactitud _ _ _ _ _).mp h
  obtain ⟨z,u,_,he⟩ := multiplo (k:=k) v hc
  have hz := levantar hv u
  rw [←he,←Nat.mod_add_div z (2^k),Nat.mul_add,Nat.mul_left_comm C (2^k)] at hz
  refine ⟨z%2^k,Nat.mod_lt _ (Nat.two_pow_pos k),fun t => ?_⟩
  rw [Nat.mul_add,Nat.mul_left_comm C (2^k)]
  exact levantar (bajar hz) _

theorem paso_lista {D x m : Nat} (hd : D≤7) (he : EnCiclo x m) (k : Nat) :
    lista D x (m+2) k ↔ lista D x m k := by
  apply exists_congr
  intro j
  dsimp only
  have ho := he 0 (by decide)
  rw [Dirigir.destino_cero] at ho
  obtain ⟨ha,hp⟩ := dos ho
  obtain ⟨hb,hq⟩ := dos (he (j.val+1) (by omega))
  rw [ha,hb,hp,hq,show peso m (destino x (j.val+1))+1+2*(j.val+1)=
    peso m (destino x (j.val+1))+2*(j.val+1)+1 by omega,exactitud,exactitud]
  have h3 (a b p q v : Nat) : Alineado k a b (p+1) (q+1) v ↔ Alineado k a b p q (3*v) := by
    simp only [Alineado,Nat.pow_succ,Nat.mul_assoc,←Nat.add_assoc,Nat.add_right_cancel_iff]
  simp only [h3]
  constructor
  · rintro ⟨v,h⟩
    exact ⟨3*v,h⟩
  intro h
  obtain ⟨w,_,hw⟩ := escoger (by decide : 3%2=1)
    ((exactitud k (iterar m x) (iterar m (destino x (j.val+1))) (peso m x)
      (peso m (destino x (j.val+1))+2*(j.val+1))).mpr h)
  exact ⟨w+2^k*0,hw 0⟩

theorem repetir_corte {D x m k : Nat} (hd : D≤7) (he : EnCiclo x m)
    (hb : Corte D x m k) (r : Nat) : Corte D x (m+2*r) k := by
  induction r with
  | zero => exact hb
  | succ r ih =>
    have hs : EnCiclo x (m+2*r) := by
      generalize 2*r=t
      induction t with
      | zero => exact he
      | succ _ h => exact siguiente h
    unfold Corte
    rw [Nat.mul_succ,←Nat.add_assoc,paso_lista hd hs,paso_lista hd hs]
    exact ih


#print axioms escoger
#print axioms repetir_corte
end SeparacionP
