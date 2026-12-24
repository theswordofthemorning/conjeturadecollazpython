import CodexBAvocetasLosUnosDetrasDelHueco

/- Codex B · R1143 · Avocetas. Un criterio con enteros decide cuándo la elección de escala deja peso suficiente. El coste multiplicativo crece como mucho con la sexta potencia del plazo más dos. -/
namespace CodexBAvocetasElCosteDeLasDosEscalas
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

def precio (H q : ℕ) := 16*(64*(q+2))^6*3^H

theorem factor (s : ℕ) : 2^(s+s)*3^(s+s)≤(2^s)^6 := by
  calc
    _ = (2*3)^(s+s) := by rw [mul_pow]
    _ ≤ (2^3)^(s+s) := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [←pow_mul,←pow_mul,show 3*(s+s)=s*6 by omega]

theorem paga (f : 2^s≤ancho d t) (v : precio H (d+t)*2^t≤3^d) :
    16*2^(s+s+t)*3^(H+(s+s))≤3^d := by
  have z : 2^(s+s)*3^(s+s)≤(64*(d+t+2))^6 :=
    (factor s).trans (Nat.pow_le_pow_left f 6)
  apply le_trans _ v
  calc
    _ = 16*(2^(s+s)*3^(s+s))*3^H*2^t := by rw [pow_add,pow_add 3 H];ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 z))

theorem sitio (z : 32*(d+t+2)≤2^s) (b : 16*2^(s+s+t)*3^(H+(s+s))≤3^d) :
    H+(s+s)+4≤d := by
  have c : 3^4≤16*2^(s+s+t) := by
    have l := Nat.pow_le_pow_right (by decide : 0<2) (by omega : s≤s+s+t)
    omega
  have v : 3^(H+(s+s)+4)≤3^d := by
    rw [pow_add,mul_comm]
    exact (Nat.mul_le_mul_right _ c).trans b
  exact le_of_not_gt fun a=>v.not_gt (Nat.pow_lt_pow_right (by decide) a)

theorem peso_suficiente (l : H+(s+s)+4≤d) (b : 16*2^(s+s+t)*3^(H+(s+s))≤3^d)
    (W : ℕ) : 16*2^(s+s+t)≤3^(W+(d-(s+s)-H)) := by
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<3) (Nat.le_add_left (d-(s+s)-H) W))
  apply Nat.le_of_mul_le_mul_right _ (show 0<3^(H+(s+s)) by positivity)
  rw [←pow_add,show d-(s+s)-H+(H+(s+s))=d by omega]
  exact b

theorem hueco (g : Racha H W (3^W-1) L) (v : precio H (d+t)*2^t≤3^d) :
    Hueco d L (d+t) := by
  obtain ⟨s,z,f⟩ := digitos d t
  have b := paga f v
  have l := sitio z b
  exact semilla g z l (peso_suficiente l b W)

end CodexBAvocetasElCosteDeLasDosEscalas
#print axioms CodexBAvocetasElCosteDeLasDosEscalas.factor
#print axioms CodexBAvocetasElCosteDeLasDosEscalas.paga
#print axioms CodexBAvocetasElCosteDeLasDosEscalas.sitio
#print axioms CodexBAvocetasElCosteDeLasDosEscalas.peso_suficiente
#print axioms CodexBAvocetasElCosteDeLasDosEscalas.hueco
