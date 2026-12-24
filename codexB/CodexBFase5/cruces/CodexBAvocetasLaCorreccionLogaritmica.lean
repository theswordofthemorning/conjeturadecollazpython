import CodexBAvocetasUnCuartoDeLosBloques

/- Codex B · R1156 · Avocetas. Se descuenta dieciséis más la parte entera del logaritmo binario de la altura. Se conserva al menos un cuarto de los bloques. -/
namespace CodexBAvocetasLaCorreccionLogaritmica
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
open CodexBAvocetasUnCuartoDeLosBloques (varios)
open CodexBAvocetasElPolinomioFrenteAlExponencial (constante alto)

def bits (d : ℕ) := 16+Nat.log 2 d

def factor (H d : ℕ) := 3^H*6^(bits d)

theorem caben (p : 1≤d) (v : Q≤3*d) : 8192*(Q+1)≤2^bits d := by
  have e := Nat.lt_pow_succ_log_self (by decide : 1<2) d
  rw [pow_succ] at e
  rw [bits,pow_add]
  omega

theorem arriba (p : 1≤d) : factor H d≤2^48*3^H*d^3 := by
  calc
    _ ≤ 3^H*(2^3)^bits d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 2^48*3^H*(2^Nat.log 2 d)^3 := by
      rw [←pow_mul,bits,mul_add,show 3*16=48 by decide,mul_comm 3,pow_add,pow_mul]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.pow_log_le_self _ (by omega)) _)

theorem temprano (h : 4*H+116≤d) : factor H d*2^d≤6^d := by
  have l : factor H d≤constante H*d^6 := by
    apply (arriba (by omega)).trans
    unfold constante
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by decide)))
      (Nat.pow_le_pow_right (by omega) (by decide))
  calc
    _ ≤ 3^d*2^d := Nat.mul_le_mul_right _ (l.trans (alto h))
    _ = _ := by rw [←mul_pow];rfl

theorem posterior (g : Racha H W (3^W-1) L) (p : 1≤d) (l : d≤Q)
    (r : factor H d*2^Q≤6^d) : Paquetes d (bits d) L Q := by
  have u : 2^Q≤2^(3*d) := by
    have c : 0<factor H d := by unfold factor;positivity
    rw [pow_mul]
    exact ((Nat.le_mul_of_pos_left _ c).trans r).trans (Nat.pow_le_pow_left (by decide) _)
  have v : Q≤3*d := le_of_not_gt fun k=>u.not_gt (Nat.pow_lt_pow_right (by decide) k)
  exact varios g l (caben p v) r

end CodexBAvocetasLaCorreccionLogaritmica
#print axioms CodexBAvocetasLaCorreccionLogaritmica.caben
#print axioms CodexBAvocetasLaCorreccionLogaritmica.arriba
#print axioms CodexBAvocetasLaCorreccionLogaritmica.temprano
#print axioms CodexBAvocetasLaCorreccionLogaritmica.posterior
