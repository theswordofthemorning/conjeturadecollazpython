import CodexBLaParteFijaDelBloque

/- Codex B · R391. En la ampliación de un mismo mapa de primeras parejas se puede multiplicar la altura por al menos ocho o dividirla por al menos sesenta y cuatro en cada bloque. -/
namespace CodexBSubirOBajarConElMismoDibujo
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBLaFaseDeLaCopia (copia Marca fase)
open CodexBCadaBloqueLeeUnaLetra (baja sube divide)
open CodexBAmpliarTodasLasPrimerasParejas (PrimeraEn texto multiplica exacta)
open CodexBPrimerAnchoSinRepetidos (Separa)
open CodexBUnaSolaParejaAdelanta (existe)
open CodexBElInicioDeCadaCambio (Cambio aparece cambia unica exactamente)
open CodexBElZoomHastaCualquierCorte (Dibuja escala viaje limpia cambios)
open CodexBEscribirTodosLosBits (alzada Escribe solo_uno)
open CodexBCopiaSimultanea (D alza)
open CodexBRamificacionDeUnaFecha (conserva)
open CodexBDosBloquesDeParidad (criterio)
open CodexBAmpliacionEnCadaSubfamilia (cabecera marca rama prefijo)
open CodexBCuatroEnUnaFranjaDeCambios (franja)
open CodexBCadaBloqueLeeUnaLetra (coloca fin)
open CodexBVisita (paso)
open CodexBPrecioInverso (primer)
open CodexBCopiasEnProgresion (positivo)
open CodexBLaParteFijaDelBloque (Plano medio pares impares cota)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s c w z : ℕ → ℕ} {a b d h i j k L m n p q r t u v x y H N A B I J K : ℕ}
set_option maxHeartbeats 2250000

theorem chico (l : 16≤d) : 64*(8*3^(d+1))≤2^(2*d+4) := by
  induction d, l using Nat.le_induction with
  | base => decide +kernel
  | succ d h ih =>
    rw [show 2*(d+1)+4=2*d+4+2 by omega,pow_add 2 (2*d+4) 2,pow_succ 3 (d+1)]
    omega

theorem grande (l : 16≤d) : 2^(3*d+6)*8≤3^(2*d+4) := by
  induction d, l using Nat.le_induction with
  | base => decide +kernel
  | succ d h ih =>
    rw [show 3*(d+1)+6=3*d+6+3 by omega,show 2*(d+1)+4=2*d+4+2 by omega,
      pow_add 2 (3*d+6) 3,pow_add 3 (2*d+4) 2]
    omega

theorem sube_cota (l : 16≤d) (p : 3*d+6≤L) : 2^L*8≤3^(L-d-2) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [show 3*d+6+k-d-2=2*d+4+k by omega,pow_add 2 (3*d+6) k,pow_add 3 (2*d+4) k,mul_right_comm]
  exact Nat.mul_le_mul (grande l) (Nat.pow_le_pow_left (by decide : 2≤3) k)

theorem descenso (l : 16≤d) (p : 2*d+4≤L) (z : 0<x) (g : Plano x L d 0) :
    64*iterar L x≤x := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<8*3^(d+1))
  rw [←mul_assoc,mul_comm _ 64]
  exact (Nat.mul_le_mul_right _ ((chico l).trans (Nat.pow_le_pow_right (by decide) p))).trans
    (cota p z g)

theorem ascenso (l : 16≤d) (p : 3*d+6≤L) (g : Plano x L d 1) :
    8*x ≤ iterar L x := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^L)
  rw [←mul_assoc]
  exact (Nat.mul_le_mul_right _
    ((sube_cota l p).trans (Nat.pow_le_pow_right (by decide) (impares (by omega) g)))).trans
    (BasesPadres.cota _ _)

theorem cae (l : 16≤d) (p : 2*d+4≤L) (z : 0<x)
    (g : Dibuja x L H (cabecera a d 1) s) (y : (k+1)*L≤2*H) :
    64*iterar ((k+1)*L) x ≤ iterar (k*L) x := by
  rw [Nat.succ_mul k L,sumar]
  exact descenso l p (positivo z _) (medio p g y)

theorem trepa (l : 16≤d) (p : 3*d+6≤L)
    (g : Dibuja x L H (cabecera a d 0) s) (y : (k+1)*L≤2*H) :
    8*iterar (k*L) x ≤ iterar ((k+1)*L) x := by
  rw [Nat.succ_mul k L,sumar]
  exact ascenso l p (medio (by omega) g y)

end CodexBSubirOBajarConElMismoDibujo
#print axioms CodexBSubirOBajarConElMismoDibujo.chico
#print axioms CodexBSubirOBajarConElMismoDibujo.grande
#print axioms CodexBSubirOBajarConElMismoDibujo.sube_cota
#print axioms CodexBSubirOBajarConElMismoDibujo.descenso
#print axioms CodexBSubirOBajarConElMismoDibujo.ascenso
#print axioms CodexBSubirOBajarConElMismoDibujo.cae
#print axioms CodexBSubirOBajarConElMismoDibujo.trepa
