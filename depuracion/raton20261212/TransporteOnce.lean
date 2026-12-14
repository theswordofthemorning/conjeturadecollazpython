/- Transporte simultáneo de todos los candidatos al índice k/2. -/
import FamiliaOnce

namespace Transporte
open Salidas Copa TresUnos SaltoTrece SieteRelojes Banda

def fila (k : Nat) := 15*k+11
def sitio (k j : Nat) := destino (fila k) j
def Ocho (k : Nat) := ∀ j, j≤7 → Junta (sitio k j) (sitio (k/2) j)

theorem cero (k : Nat) : sitio k 0=fila k := by
  have h := SieteRelojes.escala (fila k) 0
  unfold sitio
  simp only [Nat.pow_zero,Nat.one_mul] at h
  omega

theorem bajar {k : Nat} (h : Ocho k) (j : Nat) (hj : j≤7) :
    Junta (fila k) (sitio k j) ↔ Junta (fila (k/2)) (sitio (k/2) j) := by
  have hh := h 0 (by decide)
  rw [cero,cero] at hh
  exact ⟨fun he => trans (vuelta hh) (trans he (h j hj)),
    fun he => trans hh (trans he (vuelta (h j hj)))⟩

theorem mismo_salto {k : Nat} (h : Ocho k) : Acierto (fila k) ↔ Acierto (fila (k/2)) := by
  constructor
  · rintro ⟨j,h1,h2,he⟩
    exact ⟨j,h1,h2,(bajar h j h2).mp he⟩
  · rintro ⟨j,h1,h2,he⟩
    exact ⟨j,h1,h2,(bajar h j h2).mpr he⟩

theorem basta : (∀ n, 0<n → Llega n) ↔
    ∀ k, 0<k → ¬Ocho k → Acierto (fila k) := by
  constructor
  · exact fun h k _ _ => Ramas.once.mp h k
  intro h
  apply Ramas.once.mpr
  intro k
  change Acierto (fila k)
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k=0
    · subst k
      exact ⟨1,by decide,by decide,0,8,by decide⟩
    by_cases ht : Ocho k
    · exact (mismo_salto ht).mpr (ih _ (by omega))
    exact h k (by omega) ht

theorem correr (k j r : Nat) : sitio (k+r) j=sitio k j+9^j*(15*r) := by
  have h1 := SieteRelojes.escala (fila (k+r)) j
  have h2 := SieteRelojes.escala (fila k) j
  rw [show 4*fila (k+r)+1=(4*fila k+1)+4*(15*r) by unfold fila; omega,
      Nat.mul_add,← h2,Nat.mul_left_comm (9^j) 4] at h1
  unfold sitio
  omega

def Tabla (k h p a b : Nat) := ∀ j : Fin 8,
  iterar h (sitio k j.val)=(if j.val=0 then a else b) ∧ peso h (sitio k j.val)+2*j.val=p

instance tablaDec (k h p a b : Nat) : Decidable (Tabla k h p a b) := by
  unfold Tabla
  infer_instance

theorem tabla_entera {k h p a b : Nat} (ht : Tabla k h p a b) (v j : Nat) (hj : j≤7) :
    iterar h (sitio (k+2^h*v) j)=(if j=0 then a else b)+3^p*(15*v) := by
  obtain ⟨hs,hw⟩ := ht ⟨j,by omega⟩
  change iterar h (sitio k j)=(if j=0 then a else b) at hs
  change peso h (sitio k j)+2*j=p at hw
  rw [correr,Nat.mul_left_comm 15 (2^h),Nat.mul_left_comm (9^j) (2^h), trasladar,hs,
      ← Nat.mul_assoc, show 9^j=3^(2*j) by rw [Nat.pow_mul], ← Nat.pow_add,hw]

#print axioms basta
#print axioms tabla_entera

def Pasa (k h : Nat) := ∀ j, j≤7 →
    iterar (h+1) (sitio k j)=iterar h (sitio (k/2) j) ∧
    peso (h+1) (sitio k j)=peso h (sitio (k/2) j)

theorem criba (plazo : Nat → Nat) : (∀ n, 0<n → Llega n) ↔
    ∀ k, 0<k → ¬ Pasa k (plazo k) → Acierto (fila k) := by
  constructor
  · exact fun h k _ _ => Ramas.once.mp h k
  intro h
  apply basta.mpr
  intro k hk ho
  apply h k hk
  exact fun hp => ho (fun j hj => ⟨plazo k+1,plazo k,(hp j hj).1⟩)

#print axioms criba
end Transporte
