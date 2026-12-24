import CodexBAvocetasDosMapasParaElMismoCriterio

/- Codex B · R1204 · Avocetas. Se pueden contar bloques de las seis parejas dentro de cualquier prefijo binario, incluso el de ceros. -/
namespace CodexBAvocetasLaMitadDeCadaPrefijo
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

def zona (u t : ℕ) := Ioc ((2*u+1)*2^t) ((2*u+2)*2^t)

theorem largo (u t : ℕ) : (zona u t).card=2^t := by
  rw [zona,Nat.card_Ioc,show 2*u+2=2*u+1+1 by omega,add_mul _ 1,one_mul,Nat.add_sub_cancel_left]

theorem orden (g : 16≤2^t) (p : u<2^r) (v : m∈zona u t) :
    Rango (2^(r+1+t)) (r+4) m := by
  obtain ⟨a,b⟩ := mem_Ioc.mp v
  have l : 2^t≤m-1 := by
    have h := Nat.le_mul_of_pos_left (2^t) (show 0<2*u+1 by omega)
    omega
  have e : m≤2^(r+1+t) := by
    rw [pow_add,pow_succ]
    exact b.trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨by omega,by omega,e,?_⟩
  have h : 8*2^(r+1+t)≤(m-1)*3^(r+4) := by
    calc
      _ = 2^t*2^(r+4) := by rw [pow_add,pow_succ,pow_add];ring
      _ ≤ _ := Nat.mul_le_mul l (Nat.pow_le_pow_left (by decide) _)
  omega

theorem posicion (b : ℕ) (v : m∈zona u t) : ∃j, 0<j ∧ j<2^(b+(1+t)) ∧
    2^b*m-1=u*2^(b+(1+t))+j := by
  obtain ⟨a,y⟩ := mem_Ioc.mp v
  have l : u*2^(b+(1+t))+2≤2^b*m := by
    calc
      _ ≤ u*2^(b+(1+t))+2^b*2^t+2^b := by
        have h : 0<2^b*2^t := by positivity
        have p : 0<2^b := by positivity
        omega
      _ = 2^b*((2*u+1)*2^t+1) := by rw [pow_add,pow_add];ring
      _ ≤ _ := Nat.mul_le_mul_left _ a
  have h : 2^b*m≤u*2^(b+(1+t))+2^(b+(1+t)) := by
    calc
      _ ≤ 2^b*((2*u+2)*2^t) := Nat.mul_le_mul_left _ y
      _ = _ := by rw [pow_add,pow_add];ring
  exact ⟨2^b*m-1-u*2^(b+(1+t)),by omega,by omega,by omega⟩

theorem extremo (b : ℕ) : 2^b*escala b 1=6^b := by
  have h := (sigue (d:=0) (y:=1) rfl b).2
  simp only [cuenta,zero_add] at h
  rw [escala,h,←mul_pow,show 2*3=6 by decide]

end CodexBAvocetasLaMitadDeCadaPrefijo
#print axioms CodexBAvocetasLaMitadDeCadaPrefijo.largo
#print axioms CodexBAvocetasLaMitadDeCadaPrefijo.orden
#print axioms CodexBAvocetasLaMitadDeCadaPrefijo.posicion
#print axioms CodexBAvocetasLaMitadDeCadaPrefijo.extremo
