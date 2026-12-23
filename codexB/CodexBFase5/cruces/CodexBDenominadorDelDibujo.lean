import CodexBFalsaFuga

/- Codex B · R175. Denominador absoluto de la fracción que
   cerraría una palabra de T. También se lee en el salto real.
   No se supone repetición de la etiqueta final. -/
namespace CodexBDenominadorDelDibujo
open Salidas (iterar)
open Reinicios (peso)
open CodexBRepartoDirecto (exceso entera)
open CodexBCongruenciaDeTramos (distancia)
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (punta)
open CodexBRelojDeMarcas (reloj)
open CodexBTramosDeUves (Trazo relojes)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {n x y m w v d a b : ℕ}
set_option maxHeartbeats 1250000

def margen (n x : ℕ) := Nat.dist (2^n) (3^peso n x)
def comun (n x : ℕ) := (margen n x).gcd (exceso n x)
def den (n x : ℕ) := margen n x / comun n x
noncomputable def coste (w d : ℕ) := den (reloj w d) (punta w)

theorem distintos (h : 0<a) (b : ℕ) : 2^a≠3^b := by
  have o : (3^b)%2=1 := by rw [Nat.pow_mod,show 3%2=1 by decide,one_pow];decide
  have v : 2∣2^a := by simpa only [pow_one] using Nat.pow_dvd_pow 2 (show 1≤a from h)
  omega

theorem positivo (h : 0<n) (x : ℕ) : 0<margen n x :=
  Nat.dist_pos_of_ne (distintos h _)

theorem coprimo (n x : ℕ) : Nat.Coprime (2^n) (margen n x) := by
  have t := (show Nat.Coprime 2 3 by decide).pow n (peso n x)
  rcases le_total (2^n) (3^peso n x) with h|h
  · rw [margen,Nat.dist_eq_sub_of_le h]
    exact (Nat.coprime_sub_self_right h).mpr t
  rw [margen,Nat.dist_comm,Nat.dist_eq_sub_of_le h]
  exact (Nat.coprime_self_sub_right h).mpr t

theorem factores (h : m∣margen n x) :
    m∣exceso n x ↔ m∣Nat.dist x (iterar n x) := by
  have g : 2^n ≡ 3^peso n x [MOD m] := distancia.mpr h
  have a : Nat.Coprime (2^n) m := Nat.Coprime.of_dvd_right h (coprimo n x)
  rw [←distancia]
  constructor
  · intro l
    apply Nat.ModEq.cancel_left_of_coprime a.symm
    rw [entera]
    simpa only [add_zero] using (g.mul_right x).add (Nat.modEq_zero_iff_dvd.mpr l).symm
  intro e
  have t := e.symm.mul_left (2^n)
  rw [entera] at t
  apply Nat.modEq_zero_iff_dvd.mp
  exact Nat.ModEq.add_left_cancel (g.symm.mul_right x) (by simpa only [add_zero] using t)

theorem salto (n x : ℕ) : comun n x=(margen n x).gcd (Nat.dist x (iterar n x)) := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((factores (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _))
  exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((factores (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _))

theorem uno (h : 0<n) (e : iterar n x=x) : den n x=1 := by
  rw [den,salto,e,Nat.dist_self,Nat.gcd_zero_right,Nat.div_self (positivo h _)]

theorem limite (e : iterar n x≠x) : margen n x ≤ den n x*Nat.dist x (iterar n x) := by
  have t : den n x*comun n x=margen n x := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  calc
    _ = _ := t.symm
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.dist_pos_of_ne (Ne.symm e))
      (by rw [salto];exact Nat.gcd_dvd_right _ _))

theorem dibujo (p : viajero w) (q : viajero v) (h : Trazo w v d) :
    coste w d=coste v d := by
  have a := (relojes p q h).2
  have b := CodexBConstanteDeLaVuelta.constante p q h
  unfold CodexBTramosDeUves.total at a
  unfold CodexBConstanteDeLaVuelta.B at b
  unfold coste den comun margen
  rw [a,b,(relojes p q h).1]

end CodexBDenominadorDelDibujo
#print axioms CodexBDenominadorDelDibujo.distintos
#print axioms CodexBDenominadorDelDibujo.positivo
#print axioms CodexBDenominadorDelDibujo.coprimo
#print axioms CodexBDenominadorDelDibujo.factores
#print axioms CodexBDenominadorDelDibujo.salto
#print axioms CodexBDenominadorDelDibujo.uno
#print axioms CodexBDenominadorDelDibujo.limite
#print axioms CodexBDenominadorDelDibujo.dibujo
