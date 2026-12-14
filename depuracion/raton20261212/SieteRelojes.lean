/- Los siete visitantes R^j(x), con R(x)=9x+2. -/
import BloquesTrece
import DesfaseTrece

namespace SieteRelojes
open Salidas Copa TresUnos SaltoTrece BloquesTrece

def destino (x j : Nat) : Nat := (9^j*(4*x+1)-1)/4

theorem escala (x j : Nat) : 4*destino x j+1 = 9^j*(4*x+1) := by
  have h : 9^j*(4*x+1)%4=1 := by
    have h1 : (4*x+1)%4=1 := by omega
    rw [Nat.mul_mod, Nat.pow_mod, h1]
    simp
  unfold destino
  omega

theorem siguiente (x j : Nat) : destino x (j+1)=9*destino x j+2 := by
  have h := escala x (j+1)
  rw [Nat.pow_succ',Nat.mul_assoc,← escala] at h
  omega

def Regla (D : Nat) : Prop :=
  ∀ x, x%3=2 → ∃ d, 1≤d ∧ d≤D ∧ Junta x (destino x d)

theorem cuatro (x : Nat) : Junta (4*x) x := ⟨2,0,dobles 2 x⟩

theorem equivalencia : (∀ n, 0<n → Llega n) ↔ Regla 7 := by
  constructor
  · intro h x hx
    have hs : destino x 1=9*destino x 0+2 := siguiente x 0
    obtain ⟨i,hi⟩ := h x (by omega)
    obtain ⟨j,hj⟩ := h (destino x 1) (by omega)
    exact ⟨1,by decide,by decide,i,j,hi.trans hj.symm⟩
  intro h
  apply BloquesTrece.equivalencia.mpr
  intro w hw
  obtain ⟨j,hl,hu,he⟩ := h (w/4) (by omega)
  have hh := escala (w/4) j
  rw [show 4*(w/4)+1=w by omega] at hh
  refine ⟨j,hl,hu,?_⟩
  rw [show w-1=4*(w/4) by omega,← hh, Nat.add_sub_cancel]
  exact trans (cuatro _) (trans he (vuelta (cuatro _)))

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

theorem siete_de_89 : ∀ d, 1≤d → d≤7 →
    Junta 89 (destino 89 d) ∧ ∀ i, iterar i 89 ≠ iterar i (destino 89 d) := by
  have ha : iterar 170 89 = 2 := by decide
  have ht : ∀ j : Fin 7, iterar 170 (destino 89 (j.val+1)) = 1 := by decide +kernel
  intro d hd he
  have hb := ht ⟨d-1,by omega⟩
  change iterar 170 (destino 89 (d-1+1))=1 at hb
  rw [Nat.sub_add_cancel hd] at hb
  refine ⟨⟨171,170,?_⟩,fun j h => DesfaseTrece.separados hb ha j h.symm⟩
  rw [show 171=170+1 by decide, sumar,ha,hb]
  decide

theorem septimo : destino 89 7 = 426879983 ∧ iterar 149 (destino 89 7)=89 := by
  decide

#print axioms equivalencia
#print axioms siete_de_89
#print axioms septimo
end SieteRelojes
