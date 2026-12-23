import CodexBCuantasVueltas
import CodexBCualquierProgresion

/- Codex B · Una vez fijado el número exacto de vueltas se puede
   imponer cualquier viajero posterior, incluso a gran distancia. -/
namespace CodexBTrasLasVueltas
open Salidas (iterar)
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue)
open CodexBResiduoDeLaUve (escala)
open CodexBRelojDeMarcas (reloj)
open CodexBTramosDeUves (Trazo)
open CodexBCongruenciaDeTramos (positiva)
open CodexBVueltaDeUves (Vueltas)
open CodexBCuantasVueltas (Justas cambia)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
variable {w z u d n : ℕ}
set_option maxHeartbeats 1000000

theorem fase (p : viajero w) (l : 0<d) (a : Vueltas w d 0) (n : ℕ) :
    ∃ x q, viajero x ∧ 0<q ∧ 589824*q=escala w*2^((n+1)*reloj w d+1) ∧
    ∀ t, let y := x+589824*(q*t)
      viajero y ∧ Trazo w y d ∧ Justas y d n := by
  obtain ⟨x,h,g⟩ := cambia p l a n
  obtain ⟨q,e⟩ : 589824∣escala w*2^((n+1)*reloj w d+1) := by
    apply dvd_mul_of_dvd_left
    unfold escala CodexBTraduceGanador.paso
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have b := Nat.mul_pos (positiva w) (show 0<2^((n+1)*reloj w d+1) by positivity)
  rw [e] at b g
  refine ⟨x,q,h,Nat.pos_of_mul_pos_left b,e.symm,fun t=>?_⟩
  simpa only [mul_assoc] using g t

theorem dirige (p : viajero w) (l : 0<d) (a : Vueltas w d 0) (q : viajero z) (n B N : ℕ) :
    ∃ y j, B<y ∧ N<j ∧ viajero y ∧ Trazo w y d ∧ Justas y d n ∧ sigue^[j] y=z := by
  obtain ⟨x,r,h,t,_,f⟩ := fase p l a n
  obtain ⟨i,j,g,k,e⟩ := CodexBCualquierProgresion.dirige h t q B N
  have b : i≤589824*(r*i) := le_trans (Nat.le_mul_of_pos_left _ t) (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨v,u,s⟩ := f i
  exact ⟨_,j,by omega,k,v,u,s,e⟩

theorem alcanza (p : viajero w) (l : 0<d) (a : Vueltas w d 0) (q : u%3≠0) (n B N : ℕ) :
    ∃ y j, B<y ∧ N<j ∧ viajero y ∧ Trazo w y d ∧ Justas y d n ∧ iterar j y=u := by
  obtain ⟨x,h,g⟩ := cambia p l a n
  have b := Nat.mul_pos (positiva w) (show 0<2^((n+1)*reloj w d+1) by positivity)
  obtain ⟨i,j,e,f,t⟩ := CodexBCualquierProgresion.alcanza b q x B N
  obtain ⟨v,k,s⟩ := g i
  have := Nat.le_mul_of_pos_left i b
  exact ⟨_,j,by omega,f,v,k,s,t⟩

end CodexBTrasLasVueltas
#print axioms CodexBTrasLasVueltas.fase
#print axioms CodexBTrasLasVueltas.dirige
#print axioms CodexBTrasLasVueltas.alcanza
