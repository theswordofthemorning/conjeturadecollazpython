import CodexBEnsayoDeCierre

/- Codex B · El mismo entero reducido da el número de vueltas de
   este viajero y responde si el dibujo admite un ciclo positivo.
   La suma B se cancela en la segunda prueba. -/
namespace CodexBCuentaUnSoloSalto
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue punta)
open CodexBResiduoDeLaUve (M inyectiva)
open CodexBRelojDeMarcas (reloj cotas)
open CodexBTramosDeUves (total)
open CodexBVueltaDeUves (Vueltas una)
open CodexBLimiteDelBucle (hueco divide exactas)
open CodexBConstanteDeLaVuelta
open CodexBEnsayoDeCierre (Pasa coprimo criterio Cierra)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w z d n : ℕ}
set_option maxHeartbeats 1250000

noncomputable def salto (w d : ℕ) := hueco w d/M

theorem multiplo (p : viajero w) (a : Vueltas w d 0) : hueco w d=M*salto w d := by
  have h := (divide p).mp a
  rw [zero_mul,pow_zero,mul_one] at h
  exact (Nat.mul_div_cancel' h).symm

theorem esta (p : viajero w) (a : Vueltas w d 0) :
    Vueltas w d n ↔ 2^(n*reloj w d)∣salto w d := by
  rw [divide p,multiplo p a]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by unfold M;positivity),Nat.mul_dvd_mul_left _⟩

theorem cancelar (p : viajero w) (l : 0<d) (a : Vueltas w d 0)
    (r : 0<total w d) (g : 3^total w d<2^reloj w d) :
    saldo w d∣B w d ↔ saldo w d∣salto w d := by
  have h := coprimo (l.trans_le (cotas p d).1) r g
  have c := (Nat.Coprime.of_dvd_left (dvd_mul_left _ _) h)
  have f := (Nat.Coprime.of_dvd_left (dvd_mul_right _ _) h)
  have v : 2^reloj w d*punta w=3^total w d*punta w+saldo w d*punta w := by
    rw [←add_mul,saldo,Nat.add_sub_of_le g.le]
  have u : saldo w d∣B w d ↔ punta w ≡ punta (sigue^[d] w) [MOD saldo w d] := by
    constructor
    · intro e
      apply Nat.ModEq.cancel_left_of_coprime c.symm
      rw [v,valor p d]
      exact ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (saldo w d) _)).trans
        (Nat.modEq_zero_iff_dvd.mpr e).symm).add_left _
    intro b
    have t := b.mul_left (2^reloj w d)
    rw [v,valor p d] at t
    exact Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.add_left_cancel' _ t).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  rw [u,CodexBCongruenciaDeTramos.distancia]
  change saldo w d∣hueco w d ↔ _
  rw [multiplo p a]
  exact ⟨f.symm.dvd_of_dvd_mul_left,fun b=>dvd_mul_of_dvd_right b _⟩

theorem cualquiera (p : viajero w) (l : 0<d) (a : Vueltas w d 0) :
    (∃! x, Cierra w d x) ↔
      3^total w d<2^reloj w d ∧ 0<total w d ∧ saldo w d∣salto w d := by
  rw [←criterio p l a,Pasa]
  exact ⟨fun ⟨g,r,e⟩=>⟨g,r,(cancelar p l a r g).mp e⟩,
    fun ⟨g,r,e⟩=>⟨g,r,(cancelar p l a r g).mpr e⟩⟩

theorem fijo (p : viajero w) (a : Vueltas w d 0) : salto w d=0 ↔ sigue^[d] w=w := by
  constructor
  · intro h
    by_contra t
    have b := CodexBLimiteDelBucle.positivo p t
    rw [multiplo p a,h,mul_zero] at b
    omega
  intro e
  rw [salto,hueco,e,Nat.dist_eq_zero rfl,Nat.zero_div]

end CodexBCuentaUnSoloSalto
#print axioms CodexBCuentaUnSoloSalto.multiplo
#print axioms CodexBCuentaUnSoloSalto.esta
#print axioms CodexBCuentaUnSoloSalto.cancelar
#print axioms CodexBCuentaUnSoloSalto.cualquiera
#print axioms CodexBCuentaUnSoloSalto.fijo
