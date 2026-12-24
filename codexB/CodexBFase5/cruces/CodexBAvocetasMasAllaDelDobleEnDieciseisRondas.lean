import CodexBAvocetasUnFinalCortoParaElMaximo

/- Codex B · R1276 · Avocetas. Las dieciséis rondas también cubren todos los índices unitarios módulo tres hasta la posición 384 cuando E es dos módulo tres. Para el otro resto sirven hasta 260. -/
namespace CodexBAvocetasMasAllaDelDobleEnDieciseisRondas
open Salidas (T iterar sumar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero exacto)
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasUnaReglaParaCuatroEntradas (Regla Estable Columna Nivel doble divide baja pisos resto)
variable {R : Regla}
open CodexBAvocetasElCosteDeUnaPreimagen (posible paso)
open CodexBAvocetasQuincePasosPosibles (Fila lista cabe toma)
variable {F₀ : Fila}
open CodexBAvocetasCopiarLasMascaras (banda par alcance primero lee)
open CodexBAvocetasDieciseisRondasParaLosRestos (aplica vuelta repite final)
open CodexBAvocetasLaPosicionDeCadaNumero (ancho lugar origen compara sube residuos avanza vuelve)
open CodexBAvocetasTresMarcasArrastranLaCuarta (Prueba Crece Tres Fiel marca ambas pareja)
variable {P : Prueba}
open CodexBAvocetasLaGarantiaDeUnaRonda (ronda)
open CodexBAvocetasCopiarLasMascaras (copia valido)
open CodexBAvocetasSeDuplicaLaFranja (Tramo todas unidad)
open CodexBAvocetasLaInduccionPorAlturas (Pares)
open CodexBAvocetasOchentaPasosParaLaBase (Final creciente pares inicial a_uno contacto sigue)
open CodexBAvocetasCadaRamaAltaTieneCompania (Una avanza cambia)
open CodexBAvocetasReunionOEntradaEnElCiclo (Alternativa delante despues Desplaza estable tres crece pares_d duplica)

def borde (e : ℕ) := if e%3=2 then 384 else 260

def comprueba (e : ℕ) :=
  let g := 81+e
  let fin := banda (borde e*g)
  (repite g 16 ||| copia 3 1 15) &&& fin=fin

instance (e : ℕ) : Decidable (comprueba e) := by unfold comprueba;infer_instance

set_option maxHeartbeats 3400000 in
theorem calculo : ∀e<81, e%3≠0 → comprueba e := by decide +kernel

theorem cubre (w : e<81) (h : e%3≠0) (l : i<borde e*(81+e)) (v : i%3≠0) :
    (repite (81+e) 16).testBit i=true := by
  have b := congrArg (fun n : ℕ=>n.testBit i) (calculo e w h)
  have a := (alcance ..).mpr l
  simp only [Nat.testBit_and,Nat.testBit_or,Bool.or_eq_true,a,Bool.and_true] at b
  rcases b with b|b
  · exact b
  have m := valido (by decide : 1<2^3) b
  have u : i%3=1 ∨ i%3=2 := by omega
  rcases u with u|u <;> rw [u] at m <;> contradiction

end CodexBAvocetasMasAllaDelDobleEnDieciseisRondas
#print axioms CodexBAvocetasMasAllaDelDobleEnDieciseisRondas.calculo
#print axioms CodexBAvocetasMasAllaDelDobleEnDieciseisRondas.cubre
