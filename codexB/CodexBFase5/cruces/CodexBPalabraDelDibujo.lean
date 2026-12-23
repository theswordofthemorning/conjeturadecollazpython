import CodexBDosSignosParaElCentro
import CodexBInduccionSinPeriodo

/- Codex B · Una propiedad de las paridades leídas dentro de
   un dibujo se conserva al trasladar todo el dibujo. -/
namespace CodexBPalabraDelDibujo
open Salidas (iterar sumar)
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue punta)
open CodexBRelojDeMarcas (reloj)
open CodexBTramosDeUves (Trazo relojes union)
open CodexBCongruenciaDeTramos (puntas)
open CodexBUnTextoLibre (Texto conserva)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
variable {w v x y z d m L i n b : ℕ} {f : ℕ → ℕ}
set_option maxHeartbeats 1250000

theorem texto (h : x ≡ y [MOD 2^L]) (l : i<L) : iterar i x%2 = iterar i y%2 := by
  rcases le_total x y with t|t
  · obtain ⟨k,r⟩ := (Nat.modEq_iff_dvd' t).mp h
    have g := conserva x L k i l
    rw [←r,Nat.add_sub_of_le t] at g
    exact g.symm
  obtain ⟨k,r⟩ := (Nat.modEq_iff_dvd' t).mp h.symm
  have g := conserva y L k i l
  rw [←r,Nat.add_sub_of_le t] at g
  exact g

def Dentro (w d b n : ℕ) (f : ℕ → ℕ) :=
  b+n≤reloj w d ∧ Texto n (iterar b (punta w)) f

theorem lleva (p : viajero w) (q : viajero x) (h : Trazo w x d) (a : Dentro w d b n f) :
    Dentro x d b n f := by
  have t := Nat.ModEq.of_mul_left _ ((puntas p q).mp h)
  refine ⟨by rw [←(relojes p q h).1];exact a.1,fun i l=>?_⟩
  rw [←sumar,←texto t (by have := a.1;omega : b+i<reloj w d),sumar]
  exact a.2 _ l

theorem inserta (p : viajero w) (a : Dentro (sigue^[d] w) m b n f) :
    Dentro w (d+m) (reloj w d+b) n f := by
  rw [Dentro,CodexBVueltaDeUves.suma,add_assoc,sumar,union p d]
  exact ⟨Nat.add_le_add_left a.1 _,a.2⟩

theorem largo (a : Dentro w d b n f) (m : ℕ) : Dentro w (d+m) b n f := by
  rw [Dentro,CodexBVueltaDeUves.suma]
  exact ⟨a.1.trans (Nat.le_add_right _ _),a.2⟩

theorem desplaza (a : Trazo w x (d+m)) : Trazo (sigue^[d] w) (sigue^[d] x) m := by
  intro i l
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply]
  exact a _ (by omega)

end CodexBPalabraDelDibujo
#print axioms CodexBPalabraDelDibujo.texto
#print axioms CodexBPalabraDelDibujo.lleva
#print axioms CodexBPalabraDelDibujo.inserta
#print axioms CodexBPalabraDelDibujo.largo
#print axioms CodexBPalabraDelDibujo.desplaza
