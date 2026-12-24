import CodexBAvocetasElCosteDeLasDosEscalas

/- Codex B · R1144 · Avocetas. La corrección de grado seis se absorbe por una potencia de dos. Las cotas fijan también desde qué altura el plazo d queda descartado. -/
namespace CodexBAvocetasElPolinomioFrenteAlExponencial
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
variable {a b c d e h i j k l m n p q r s t u v w x y z A B C D E F G H L M N P Q R U V W X : ℕ}
open CodexBAvocetasUnaColumnaJuntoAUnaFraccion (indice rama coef mas cabe delante prefijo llega)
open CodexBAvocetasMedirCualquierReloj (Cerca Vista antes luego)
open CodexBAvocetasLaSeparacionDeLosDosFactores (todas escala_mas Razones separa)
open CodexBAvocetasLosExponentesDeUnaCita (Casi cancela cita)
open Real (log)
open CodexBAvocetasDosLogaritmosEnUnaFranja (recta Estrecha estrecha)
open CodexBAvocetasElDeterminanteDeDosEscalas (incompatible)
open CodexBAvocetasUnaDeLasDosFranjasEstaVacia (una)
open CodexBAvocetasLaMismaEscalaParaTodaLaRacha (Aislada falla elige misma)
open CodexBAvocetasUnTramoSinParejaParaElCero (Hueco impide retrocede tramo)
open CodexBAvocetasUnHuecoDeLargoExponencial (ancho digitos)
open CodexBAvocetasUnaAlturaDeSemillas (Racha)
open CodexBAvocetasElegirLaFaseEnCadaAltura (Preparada prepara)
open CodexBAvocetasLaFirmaDelSufijo (Firma)
open CodexBAvocetasReflejo (uno)
open CodexBAvocetasPesoReflejado (sigue)
open CodexBAvocetasLosUnosDetrasDelHueco (semilla)
open CodexBAvocetasElCosteDeLasDosEscalas (precio hueco)

def constante (H : ℕ) := 2^58*3^H

theorem sexto (h : 36≤d) : d^6≤2^d := by
  induction d, h using Nat.le_induction with
  | base => decide
  | succ d a ih =>
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<36^6)
    calc
      _ = (36*(d+1))^6 := by rw [mul_pow]
      _ ≤ (37*d)^6 := Nat.pow_le_pow_left (by omega) _
      _ = 37^6*d^6 := by rw [mul_pow]
      _ ≤ (2*36^6)*2^d := Nat.mul_le_mul (by decide) ih
      _ = _ := by rw [pow_succ 2 d];ring

theorem potencia (g : 2*n≤d) : 2^(d+n)≤3^d := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le g
  calc
    _ = (2^3)^n*2^j := by rw [←pow_mul,←pow_add,show 2*n+j+n=3*n+j by omega]
    _ ≤ (3^2)^n*3^j := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
      (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [←pow_mul,←pow_add]

theorem alto (g : 4*H+116≤d) : constante H*d^6≤3^d := by
  calc
    _ ≤ 2^58*(2^2)^H*2^d := Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by decide) _)) (sexto (by omega))
    _ = 2^(d+(2*H+58)) := by
      rw [←pow_mul,←pow_add,←pow_add,show 58+2*H+d=d+(2*H+58) by omega]
    _ ≤ _ := potencia (by omega)

theorem polinomio (p : 1≤d) (h : q≤3*d) (H : ℕ) : precio H q≤constante H*d^6 := by
  unfold precio constante
  have v : 64*(q+2)≤2^9*d := by omega
  calc
    _ ≤ 16*(2^9*d)^6*3^H := by gcongr
    _ = _ := by rw [mul_pow,←pow_mul];ring

theorem temprano (g : Racha H W (3^W-1) L) (b : 4*H+116≤d) : Hueco d L d := by
  have v := (polinomio (by omega : 1≤d) (by omega : d≤3*d) H).trans (alto b)
  exact hueco (t:=0) g (by simpa only [add_zero,pow_zero,mul_one] using v)

end CodexBAvocetasElPolinomioFrenteAlExponencial
#print axioms CodexBAvocetasElPolinomioFrenteAlExponencial.sexto
#print axioms CodexBAvocetasElPolinomioFrenteAlExponencial.potencia
#print axioms CodexBAvocetasElPolinomioFrenteAlExponencial.alto
#print axioms CodexBAvocetasElPolinomioFrenteAlExponencial.polinomio
#print axioms CodexBAvocetasElPolinomioFrenteAlExponencial.temprano
