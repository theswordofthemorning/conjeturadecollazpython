import CodexBAvocetasMuchosTramosLargos

/- Codex B · R1155 · Avocetas. Cuando se elige el sufijo que termina en unos se pueden gastar todos los pasos que deja libres el coste de los bits altos. -/
namespace CodexBAvocetasUnCuartoDeLosBloques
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

theorem semilla (g : Racha H W (3^W-1) L) (h : H≤b) (z : 8192*(Q+1)≤2^s)
    (f : 2^Q≤2^b*3^(W+(b-H))) : Paquetes (b+s) s L Q := by
  obtain ⟨e,p,l,v⟩ := lista g h
  apply paquete z p (l.trans (Nat.pow_le_pow_right (by decide) h))
  intro j r
  rwa [v j r]

theorem reserva (h : d≤Q) (r : 3^H*6^s*2^Q≤6^d) : H+s≤d := by
  have v : 3^(H+s)*2^d≤3^d*2^d := by
    rw [pow_add,←mul_pow]
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show 3≤6 by decide) _)) (Nat.pow_le_pow_right (by decide) h)) r
  have a := Nat.le_of_mul_le_mul_right v (show 0<2^d by positivity)
  exact le_of_not_gt fun k=>a.not_gt (Nat.pow_lt_pow_right (by decide) k)

theorem coste (h : H≤b) (r : 3^H*6^s*2^Q≤6^(b+s)) (W : ℕ) :
    2^Q≤2^b*3^(W+(b-H)) := by
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<3)
    (Nat.le_add_left (b-H) W)))
  apply Nat.le_of_mul_le_mul_left _ (show 0<3^H*6^s by positivity)
  calc
    _ ≤ 6^(b+s) := r
    _ = 2^b*3^b*6^s := by rw [pow_add,←mul_pow];rfl
    _ = 3^H*6^s*(2^b*3^(b-H)) := by
      rw [show 3^b=3^H*3^(b-H) by rw [←pow_add,Nat.add_sub_of_le h]]
      ring

theorem varios (g : Racha H W (3^W-1) L) (h : d≤Q) (z : 8192*(Q+1)≤2^s)
    (r : 3^H*6^s*2^Q≤6^d) : Paquetes d s L Q := by
  have a := reserva h r
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : s≤d)
  exact semilla g (by omega) z (coste (by omega) r W)

end CodexBAvocetasUnCuartoDeLosBloques
#print axioms CodexBAvocetasUnCuartoDeLosBloques.semilla
#print axioms CodexBAvocetasUnCuartoDeLosBloques.reserva
#print axioms CodexBAvocetasUnCuartoDeLosBloques.coste
#print axioms CodexBAvocetasUnCuartoDeLosBloques.varios
