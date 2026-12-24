import CodexBAvocetasUnTramoSinParejaParaElCero

/- Codex B · R1141 · Avocetas. Sin preparar semillas se obtiene un tramo entero de ramas cero aisladas. El largo crece como dos a la altura menos el margen, dividido por un polinomio de grado cuatro. -/
namespace CodexBAvocetasUnHuecoDeLargoExponencial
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
open CodexBAvocetasLaMismaEscalaParaTodaLaRacha (Aislada falla elige misma)
open CodexBAvocetasUnTramoSinParejaParaElCero (Hueco impide retrocede tramo)

def ancho (d t : ℕ) := 64*(d+t+2)

theorem digitos (d t : ℕ) : ∃s, 32*(d+t+2)≤2^s ∧ 2^s≤ancho d t := by
  let n := 32*(d+t+2)
  refine ⟨Nat.log 2 n+1,(Nat.lt_pow_succ_log_self (by decide) n).le,?_⟩
  have e : 2^Nat.log 2 n≤n := Nat.pow_log_le_self _ (by unfold n;omega)
  rw [pow_succ]
  unfold ancho
  unfold n at *
  omega

theorem directa (b : s+s≤d) (z : 32*(d+t+2)≤2^s)
    (h : 16*2^(s+s+t)*(L+1)≤2^(d-(s+s))) : Hueco d L (d+t) := by
  have r : 16*(L+1)≤2^(d-(s+s)) :=
    le_trans (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ (show 0<2^(s+s+t) by positivity))) h
  apply tramo b z (by omega : L<L+1) r
  intro j l
  have v : 0<L+1-j := by omega
  apply Nat.le_of_mul_le_mul_right _ v
  exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le ..)) (h.trans (suelo v _))

theorem grande (h : 16*ancho d t^4*2^t*(L+1)≤2^d) : Hueco d L (d+t) := by
  obtain ⟨s,z,f⟩ := digitos d t
  have u : 16*2^(s+s+t)*(L+1)*2^(s+s)≤2^d := by
    calc
      _ = 16*(2^s)^4*2^t*(L+1) := by rw [pow_add,pow_add];ring
      _ ≤ 16*ancho d t^4*2^t*(L+1) := by gcongr
      _ ≤ _ := h
  have v : 2^(s+s)≤2^d := (Nat.le_mul_of_pos_left _ (by positivity)).trans u
  have e : s+s≤d := by
    by_contra! w
    exact v.not_gt (Nat.pow_lt_pow_right (by decide) w)
  apply directa e z
  apply Nat.le_of_mul_le_mul_right _ (show 0<2^(s+s) by positivity)
  rw [←pow_add,Nat.sub_add_cancel e]
  exact u

theorem necesario (g : tablero 0 1 L d (d+t)=true) :
    2^d<16*ancho d t^4*2^t*(L+1) :=
  lt_of_not_ge fun h=>impide (grande h) g

end CodexBAvocetasUnHuecoDeLargoExponencial
#print axioms CodexBAvocetasUnHuecoDeLargoExponencial.digitos
#print axioms CodexBAvocetasUnHuecoDeLargoExponencial.directa
#print axioms CodexBAvocetasUnHuecoDeLargoExponencial.grande
#print axioms CodexBAvocetasUnHuecoDeLargoExponencial.necesario
