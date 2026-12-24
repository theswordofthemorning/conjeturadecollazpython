import CodexBAvocetasUnTramoEnCadaBloque

/- Codex B · R1154 · Avocetas. Sin semillas se pueden prolongar los tramos como dos elevado a la altura menos el exceso del plazo, dividido por el cuadrado del plazo más uno. -/
namespace CodexBAvocetasMuchosTramosLargos
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBAvocetasReflejo (retro simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLasDosEscalasDelReflejo (escala cae pos suelo tope)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElFinalVistoDesdeElOtroExtremo (extra adicion)
open CodexBAvocetasUnSextoDelFactor (seis)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero)
open CodexBPendientesImpares (Cita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H I J K L M N P Q R U V W X Y Z : ℕ}
open CodexBAvocetasCadaRelojConErrorDeUnaUnidad (Entre Reloj reloj)
open CodexBAvocetasLaRazonEnUnaEscalaComun (Razon causa)
open CodexBAvocetasLosLimitesDeCadaRazon (Rango Ajuste minimo maximo)
open CodexBAvocetasDiecinuevePosicionesPorPendiente (una)
open Finset
variable {S : Finset ℕ}
open CodexBAvocetasContarLosBloques (Posible claves cantidad excepciones)
open CodexBAvocetasLaMismaEscalaParaTodaLaRacha (Aislada falla)
open CodexBAvocetasUnTramoSinParejaParaElCero (Hueco impide retrocede)

open CodexBAvocetasLasSeisParejasAisladas (Separadas cero comunes)
open CodexBAvocetasLaMitadDerechaDeLosBloques (muchos elige)
open CodexBAvocetasUnaAlturaDeSemillas (Racha)
open CodexBAvocetasElegirLaFaseEnCadaAltura (Preparada prepara)
open CodexBAvocetasLosUnosDetrasDelHueco (lista)
open CodexBAvocetasUnTramoEnCadaBloque (Desierto Paquetes paquete impiden acorta)

theorem directa (z : 8192*(b+s+t+1)≤2^s) (h : 2^(s+t)*(L+1)≤2^b) :
    Paquetes (b+s) s L (b+s+t) := by
  have r : L+1≤2^b := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) h
  apply paquete z (by omega : L<L+1) r
  intro j l
  rw [add_assoc,pow_add]
  apply Nat.mul_le_mul_left
  have v : 0<L+1-j := by omega
  apply Nat.le_of_mul_le_mul_right _ v
  exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le ..)) (h.trans (suelo v _))

theorem libre (z : 8192*(d+t+1)≤2^s) (h : (2^s)^2*2^t*(L+1)≤2^d) :
    Paquetes d s L (d+t) := by
  have e : 2^(s+t)*(L+1)*2^s≤2^d := by
    rw [show 2^(s+t)*(L+1)*2^s=(2^s)^2*2^t*(L+1) by rw [pow_add];ring]
    exact h
  have v : 2^s≤2^d := (Nat.le_mul_of_pos_left _ (by positivity)).trans e
  have k : s≤d := le_of_not_gt fun w=>v.not_gt (Nat.pow_lt_pow_right (by decide) w)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' k
  rw [pow_add 2 b s] at e
  exact directa z (Nat.le_of_mul_le_mul_right e (by positivity))

theorem grande (h : (16384*(d+t+1))^2*2^t*(L+1)≤2^d) :
    ∃ s, 8192*(d+t+1)≤2^s ∧ Paquetes d s L (d+t) := by
  obtain ⟨s,z,f⟩ := elige (d+t)
  exact ⟨s,z,libre z (le_trans (by gcongr) h)⟩

theorem coste (h : tablero 0 1 L d (d+t)=true) :
    2^d<(16384*(d+t+1))^2*2^t*(L+1) := by
  by_contra! r
  obtain ⟨s,_,y⟩ := grande r
  exact impide (impiden y) h

end CodexBAvocetasMuchosTramosLargos
#print axioms CodexBAvocetasMuchosTramosLargos.directa
#print axioms CodexBAvocetasMuchosTramosLargos.libre
#print axioms CodexBAvocetasMuchosTramosLargos.grande
#print axioms CodexBAvocetasMuchosTramosLargos.coste
