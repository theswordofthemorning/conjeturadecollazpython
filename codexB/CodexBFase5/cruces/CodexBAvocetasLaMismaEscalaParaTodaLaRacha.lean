import CodexBAvocetasUnaDeLasDosFranjasEstaVacia

/- Codex B · R1139 · Avocetas. Entre dos posiciones relativas al borde una misma elección sirve para todos los desplazamientos que cumplen las dos cotas. La primera rama no puede encontrar a ninguna de las otras tres. -/
namespace CodexBAvocetasLaMismaEscalaParaTodaLaRacha
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBAvocetasReflejo (retro simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLasDosEscalasDelReflejo (escala cae pos suelo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElFinalVistoDesdeElOtroExtremo (extra adicion)
open CodexBAvocetasUnSextoDelFactor (seis)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero)
open CodexBPendientesImpares (Cita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e h i j k l m n p q r s t u v w x y z A B C D E F G H L M N P Q R U V X : ℕ}
open CodexBAvocetasUnaColumnaJuntoAUnaFraccion (indice rama coef mas cabe delante prefijo llega)
open CodexBAvocetasMedirCualquierReloj (Cerca Vista antes luego)
open CodexBAvocetasLaSeparacionDeLosDosFactores (todas escala_mas Razones separa)
open CodexBAvocetasLosExponentesDeUnaCita (Casi cancela cita)
open Real (log)
open CodexBAvocetasDosLogaritmosEnUnaFranja (recta Estrecha estrecha)
open CodexBAvocetasElDeterminanteDeDosEscalas (incompatible)
open CodexBAvocetasUnaDeLasDosFranjasEstaVacia (una)

def Aislada (d i q : ℕ) :=
  ∀p, 0<p → p≤3 → ¬Cita q (numero 0 1 d i 0) (numero 0 1 d i p)

theorem falla (g : Aislada d i q) : acierta q (numero 0 1 d i)≠true := by
  intro u
  obtain ⟨k,l,v⟩ := (lectura ..).mp u
  exact g (k+1) (by omega) (by omega) v.1

theorem elige (l : 32*(d+t+2)≤2^s) :
    ∃ r, (r=s ∨ r=s+s) ∧ 1≤r ∧ 4≤2^r ∧ ¬Casi (2^r) (d+t+2) := by
  have b : 1≤s := by
    by_contra! e
    have u : s=0 := by omega
    rw [u,pow_zero] at l
    omega
  rcases una (by omega : 1≤d+t+2) l with f|f
  · exact ⟨s,Or.inl rfl,b,by omega,f⟩
  refine ⟨s+s,Or.inr rfl,by omega,?_,by rwa [pow_add]⟩
  exact le_trans (by omega : 4≤2^s) (Nat.pow_le_pow_right (by decide) (by omega))

theorem misma (b : s+s≤d) (l : 32*(d+t+2)≤2^s) :
    ∃r, (r=s ∨ r=s+s) ∧ 1≤r ∧ r≤d ∧ ∀e,
      16*e≤2^(d-(s+s)) → 16*2^(s+s+t)≤escala (d-(s+s)) e →
        Aislada d (indice (d-r) r e) (d+t) := by
  obtain ⟨r,a,c,f,u⟩ := elige l
  have h : r≤s+s := by omega
  refine ⟨r,a,c,by omega,fun e m n=>?_⟩
  have w : 16*e≤2^(d-r) :=
    m.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have v : 16*2^(r+t)≤escala (d-r) e := by
    apply le_trans (Nat.mul_le_mul_left 16
      (Nat.pow_le_pow_right (by decide) (by omega : r+t≤s+s+t)))
    exact n.trans (Nat.le_of_dvd (pos ..)
      (CodexBAvocetasLasDosEscalasDelReflejo.sube (by omega) _))
  intro p g j x
  have z : Cita (d-r+r+t) (rama (d-r) r e 0) (rama (d-r) r e p) := by
    unfold rama
    rwa [Nat.sub_add_cancel (by omega : r≤d)]
  have y := cita w c f v g j z
  rw [Nat.sub_add_cancel (by omega : r≤d)] at y
  exact u y

end CodexBAvocetasLaMismaEscalaParaTodaLaRacha
#print axioms CodexBAvocetasLaMismaEscalaParaTodaLaRacha.falla
#print axioms CodexBAvocetasLaMismaEscalaParaTodaLaRacha.elige
#print axioms CodexBAvocetasLaMismaEscalaParaTodaLaRacha.misma
