import CodexBBajarUnaUve
import CodexBRepartoDirecto

/- Codex B · Si un dibujo se repitiese siempre, su primer punto
   z tendría que resolver (2^L − 3^P) z = B. La constante B
   pertenece al dibujo entero, sin depender de su representante. -/
namespace CodexBConstanteDeLaVuelta
open Salidas (T iterar)
open Reinicios (peso alzar)
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue punta)
open CodexBResiduoDeLaUve (M)
open CodexBRelojDeMarcas (reloj cotas)
open CodexBTramosDeUves (Trazo relojes total union)
open CodexBCongruenciaDeTramos (puntas)
open CodexBRepartoDirecto (exceso entera paso)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {w x y z d i : ℕ}
set_option maxHeartbeats 1300000

noncomputable def B (w d : ℕ) := exceso (reloj w d) (punta w)
noncomputable def saldo (w d : ℕ) := 2^reloj w d-3^total w d

theorem positivo (i x : ℕ) : 0<exceso i x ↔ 0<peso i x := by
  induction i with
  | zero => rw [exceso,iterar,peso];simp
  | succ i ih =>
    rw [paso,Cota.sumaPeso,show peso 1 (iterar i x) = iterar i x%2 by simp [peso]]
    rw [Nat.add_pos_iff_pos_or_pos,Nat.add_pos_iff_pos_or_pos,Nat.mul_pos_iff_of_pos_left (by positivity),
      Nat.mul_pos_iff_of_pos_left (by positivity),ih]

theorem paridad (h : x ≡ y [MOD 2^i]) : exceso i x=exceso i y := by
  have f (a t : ℕ) : exceso i (a+2^i*t)=exceso i a := by
    have c := alzar i a t
    apply Nat.add_left_cancel (n:=3^peso i (a+2^i*t)*(a+2^i*t))
    rw [←entera,c.1,c.2,mul_add,entera]
    ring
  rcases le_total x y with l|l
  · obtain ⟨t,g⟩ := (Nat.modEq_iff_dvd' l).mp h
    have r := f x t
    rw [←g,Nat.add_sub_of_le l] at r
    exact r.symm
  obtain ⟨t,g⟩ := (Nat.modEq_iff_dvd' l).mp h.symm
  have r := f y t
  rw [←g,Nat.add_sub_of_le l] at r
  exact r

theorem constante (p : viajero w) (q : viajero y) (h : Trazo w y d) : B w d=B y d := by
  rw [B,B,←(relojes p q h).1]
  exact paridad (Nat.ModEq.of_mul_left _ ((puntas p q).mp h))

theorem valor (p : viajero w) (d : ℕ) :
    2^reloj w d*punta (sigue^[d] w)=3^total w d*punta w+B w d := by
  rw [←union p d,entera];rfl

theorem traslada (p : viajero w) (q : viajero y) (h : Trazo w y d) :
    2^reloj w d*punta (sigue^[d] y)=3^total w d*punta y+B w d := by
  rw [(relojes p q h).1,(relojes p q h).2,constante p q h,valor q]

theorem necesaria (p : viajero w) (q : viajero y) (l : 0<d)
    (h : Trazo w y d) (c : sigue^[d] y=y) :
    3^total w d<2^reloj w d ∧ 0<total w d ∧ B w d=saldo w d*punta y := by
  have b := CodexBBajarUnaUve.positiva q
  have g := traslada p q h
  rw [c] at g
  have a : 3^total w d≤2^reloj w d := Nat.le_of_mul_le_mul_right
    (by rw [g];exact Nat.le_add_right _ _) b
  have t : 3^total w d<2^reloj w d := by
    have f := l.trans_le (cotas p d).1
    have o : (3^total w d)%2=1 := by
      rw [Nat.pow_mod,show 3%2=1 by decide,one_pow];decide
    have v : 2∣2^reloj w d := by simpa only [pow_one] using Nat.pow_dvd_pow 2 (show 1≤reloj w d from f)
    omega
  have r : B w d=saldo w d*punta y := by
    rw [saldo,Nat.sub_mul,g,Nat.add_sub_cancel_left]
  exact ⟨t,(positivo (reloj w d) (punta w)).mp (by change 0<B w d;rw [r,saldo];exact Nat.mul_pos (by omega) b),r⟩

end CodexBConstanteDeLaVuelta
#print axioms CodexBConstanteDeLaVuelta.positivo
#print axioms CodexBConstanteDeLaVuelta.paridad
#print axioms CodexBConstanteDeLaVuelta.constante
#print axioms CodexBConstanteDeLaVuelta.valor
#print axioms CodexBConstanteDeLaVuelta.traslada
#print axioms CodexBConstanteDeLaVuelta.necesaria
