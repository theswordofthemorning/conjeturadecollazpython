import CodexBAvocetasLoQueDebeCubrirUnLector

/- Codex B · R1208 · Avocetas. Un múltiplo entero evita redondeos en la comparación con cualquier pendiente racional estrictamente menor que el logaritmo binario de seis. -/
namespace CodexBAvocetasSepararLaPendienteDelPolinomio
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasLaFirmaDelSufijo (Firma)
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas todas existen)
open CodexBAvocetasQueParidadPermiteLaLlegada (tres)
open CodexBAvocetasTrasladarLaParejaAlta (Alta baja)
open CodexBAvocetasTransportarLosCuatroRelojes (traslada)
open CodexBAvocetasCopias (amplia)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasParejas (Empareja falla)
open CodexBAvocetasLaParteBajaDeUnSoloTablero (forma)
open CodexBAvocetasDecision (encuentro)
open CodexBAvocetasUnaParejaEnLugarDeDos (Superior reloj)
open IgualdadIdentitaria (Identicos Collatz)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasUnBloqueAlineadoEnCadaAltura (Lleno dentro alineado)
open CodexBAvocetasEnCadaPrefijoHayExcepciones (Juntas acotado)
open CodexBUnSoloColorQueSeProlongue (todos)
open CodexBAvocetasTrasladarLaParejaAlta (columna)
open CodexBAvocetasUnSoloPrefijoDeLongitudAcotada (Bloque ninguno)
open CodexBAvocetasLaLecturaDeLasColumnas (Lector lee Pasa ultimo junta primero)
variable (A₀ : Lector N)
open CodexBAvocetasDosConjuntosDeEstados (entrada salida llega segura completo)
open CodexBAvocetasUnPeriodoParaLaEntradaYLaSalida (periodo)
open CodexBAvocetasAcortarUnPrefijoSinCambiarLaAltura (obliga)
open CodexBAvocetasLosEstadosDeLasExcepciones (Fiel simple imposibilidad criterio)
open CodexBAvocetasCertificado (toca lectura)
open CodexBAvocetasDosMapasParaElMismoCriterio (Exacto)
open CodexBAvocetasReflejo (retro)
open CodexBAvocetasPesoReflejado (cuenta sigue)
open CodexBAvocetasLasDosEscalasDelReflejo (escala)
open CodexBAvocetasLosLimitesDeCadaRazon (Rango)
open CodexBAvocetasContarLosBloques (claves)
open CodexBAvocetasLasSeisParejasAisladas (Separadas comunes)
open CodexBAvocetasLaMitadDeCadaPrefijo (zona largo orden posicion extremo)
open CodexBAvocetasUnaSeparacionDentroDelBloque (bastantes admite necesario)
open CodexBAvocetasElCosteDeUnBloqueCompleto (coste margen grande)
open CodexBAvocetasElPolinomioFrenteAlExponencial (sexto)
open CodexBAvocetasLoQueDebeCubrirUnLector (Cubre cubre uniforme)

def factor (B b : ℕ) := 6^B*36*(4*4*(8*b+1)*(B+4)*19)^3

def ancho (B b : ℕ) := 36+2*b+Nat.log 2 (factor B b)+1

theorem inferior (v : 2^(b+1)≤6^a) (h : 2*a*n≤d) :
    2^(2*(b+1)*n)≤6^d := by
  calc
    _ = (2^(b+1))^(2*n) := by rw [←pow_mul];congr 1;ring
    _ ≤ (6^a)^(2*n) := Nat.pow_le_pow_left v _
    _ = 6^(2*a*n) := by rw [←pow_mul];congr 1;ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h

theorem cota (p : 0<a) (l : d<2*a*(n+1)) (r : a*Q≤b*d) : Q≤2*b*(n+1) := by
  apply Nat.le_of_mul_le_mul_left _ p
  calc
    _ ≤ b*d := r
    _ ≤ b*(2*a*(n+1)) := Nat.mul_le_mul_left b l.le
    _ = _ := by ring

theorem presupuesto (p : 1≤n) (l : Q≤2*b*(n+1)) (B : ℕ) :
    6^B*36*(claves Q (B+4))^3≤factor B b*n^3 := by
  have h : 2*Q+1≤(8*b+1)*n := by
    have g := Nat.mul_le_mul_left b p
    rw [mul_one] at g
    rw [Nat.mul_succ] at l
    rw [add_mul,one_mul,mul_assoc]
    rw [mul_assoc] at l
    omega
  have t : claves Q (B+4)≤4*4*(8*b+1)*(B+4)*19*n := by
    calc
      _ ≤ 4*4*((8*b+1)*n)*(B+4)*19 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))
      _ = _ := by ring
  unfold factor
  rw [mul_assoc (6^B*36),←mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t 3)

theorem absorbe (v : ancho B b≤n) (l : Q≤2*b*(n+1)) :
    6^B*36*(claves Q (B+4))^3*2^Q≤2^(2*(b+1)*n) := by
  unfold ancho at v
  have r := Nat.lt_pow_succ_log_self (by decide : 1<2) (factor B b)
  have m : n^3≤2^n := (Nat.pow_le_pow_right (by omega : 0<n) (by decide : 3≤6)).trans
    (sexto (by omega))
  calc
    _ ≤ factor B b*n^3*2^Q := Nat.mul_le_mul_right _ (presupuesto (by omega) l _)
    _ ≤ 2^(Nat.log 2 (factor B b)+1)*2^n*2^Q :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul r.le m)
    _ ≤ _ := by
      rw [←pow_add,←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      rw [Nat.mul_succ,mul_assoc] at l
      rw [mul_add,mul_one,add_mul,mul_assoc]
      omega

end CodexBAvocetasSepararLaPendienteDelPolinomio
#print axioms CodexBAvocetasSepararLaPendienteDelPolinomio.inferior
#print axioms CodexBAvocetasSepararLaPendienteDelPolinomio.cota
#print axioms CodexBAvocetasSepararLaPendienteDelPolinomio.presupuesto
#print axioms CodexBAvocetasSepararLaPendienteDelPolinomio.absorbe
