import CodexBAvocetasUnaSeparacionDentroDelBloque

/- Codex B · R1206 · Avocetas. Si en un prefijo de a lo sumo B bits cada columna positiva reúne alguna pareja, el coste Q tiene cota explícita en B y d. -/
namespace CodexBAvocetasElCosteDeUnBloqueCompleto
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

def margen (B Q : ℕ) := 2+Nat.log 2 (claves Q (B+4))

theorem coste (h : Bloque (admite d Q) d B) :
    6^d<6^(B+margen B Q)*2^Q := by
  obtain ⟨r,v,k,rfl,u,p,f⟩ := h
  let t := Nat.log 2 (claves Q (B+4))+1
  have c : claves Q (r+4)≤claves Q (B+4) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega : r+4≤B+4))
  have e : claves Q (r+4)<2^t := c.trans_lt (Nat.lt_pow_succ_log_self (by decide) _)
  have l := necesario p e (fun j g b=>f j b (by omega))
  rw [show 1+t=margen B Q by unfold margen t;omega] at l
  rw [pow_add,pow_add 6 B,mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_left l (by positivity : 0<6^r)).trans_le
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) v))

theorem polinomio (B Q : ℕ) : 6^margen B Q≤36*(claves Q (B+4))^3 := by
  let t := Nat.log 2 (claves Q (B+4))
  have b := bastantes B Q
  have l : 2^t≤claves Q (B+4) := Nat.pow_log_le_self 2 (by omega)
  rw [margen,pow_add,show 6^2=36 by decide]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (2^3)^t := Nat.pow_le_pow_left (by decide) t
    _ = (2^t)^3 := by rw [←pow_mul,mul_comm,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left l 3

theorem grande (h : Bloque (admite d Q) d B) :
    6^d<6^B*36*(claves Q (B+4))^3*2^Q := by
  apply (coste h).trans_le
  rw [pow_add,mul_assoc (6^B) 36]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (polinomio B Q))

end CodexBAvocetasElCosteDeUnBloqueCompleto
#print axioms CodexBAvocetasElCosteDeUnBloqueCompleto.coste
#print axioms CodexBAvocetasElCosteDeUnBloqueCompleto.polinomio
#print axioms CodexBAvocetasElCosteDeUnBloqueCompleto.grande
