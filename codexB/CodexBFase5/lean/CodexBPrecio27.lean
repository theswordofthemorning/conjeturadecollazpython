import CodexBVuelta27
import CodexBControles

/- Codex B · En el 27 también el primer precio está en 59.
   La llegada a 46 con precio suficiente sólo puede partir del 27.
   La fecha del competidor no está limitada. -/
namespace CodexBPrecio27
open Salidas Reinicios CodexBControles CodexBPrecioTecho CodexBPrimeraAcotada
open CodexBVisita CodexBIdentidad
variable {x i j : ℕ}

set_option maxHeartbeats 1800000

theorem datos : iterar 58 27=46 ∧ peso 58 27=37 ∧ iterar 59 27=23 ∧ peso 59 27=37 :=
  by decide +kernel

theorem unico (h : iterar i 27=46) : i=58 := by
  by_cases u : i<58
  · have g : ∀ j : Fin 58, iterar j.val 27≠46 := by decide +kernel
    exact (g ⟨i,u⟩ h).elim
  by_contra v
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 59 ≤ i)
  rw [sumar,datos.2.2.1] at h
  exact evita_mal (k:=100) (by decide) (by decide +kernel) k h

theorem alcanza (r : iterar i x=46) (u : 2^i*3^37≤2^58*3^peso i x) :
    x=27 ∧ i=58 := by
  have h := BasesPadres.cota i x
  rw [r] at h
  have l : x<30 := by
    by_contra! m
    have a := Nat.mul_le_mul_left (2^58*3^peso i x) m
    have t := Nat.mul_le_mul_left (2^58) h
    have b := Nat.mul_le_mul_right 30 u
    have v := Nat.mul_lt_mul_of_pos_left (show 2^58*46<30*3^37 by decide +kernel)
      (show 0<2^i by positivity)
    linarith only [a,t,b,v]
  by_cases k : x=27
  · subst x;exact ⟨rfl,unico r⟩
  have g : ∀ j : Fin 30, j.val≠27 → evita 46 100 j.val=true := by decide +kernel
  exact (evita_mal (by decide) (g ⟨x,l⟩ k) i r).elim

theorem nunca : ¬Pierde 27 58 := by
  rintro ⟨z,i,_,h,w⟩
  rw [datos.1] at h
  unfold Mejora at w
  rw [datos.2.1] at w
  obtain ⟨rfl,rfl⟩ := alcanza h (by omega)
  rw [datos.2.1] at w
  omega

theorem precio : Primero 27 59 := by
  refine ⟨⟨23,0,by decide,datos.2.2.1.symm,.inl ?_⟩,
    fun _ l g=>nunca (CodexBPrecioTecho.prolonga g (by omega))⟩
  rw [datos.2.2.2]
  decide +kernel

end CodexBPrecio27

#print axioms CodexBPrecio27.alcanza
#print axioms CodexBPrecio27.precio
