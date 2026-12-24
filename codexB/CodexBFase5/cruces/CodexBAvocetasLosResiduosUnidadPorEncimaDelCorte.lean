import CodexBAvocetasMasAllaDelDobleEnDieciseisRondas

/- Codex B · R1277 · Avocetas. Traslado de la tabla extendida a todos los enteros no divisibles por tres ni por el módulo inferior. -/
namespace CodexBAvocetasLosResiduosUnidadPorEncimaDelCorte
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
open CodexBAvocetasMasAllaDelDobleEnDieciseisRondas (borde cubre)

theorem marca_u (g : Estable R) (f : Nivel R (128*2^d))
    (p : 0<x) (u : x<2^d) (c : Tres R P q) (a : Crece P) (h : Tramo P (128*2^d) t)
    (l : k<borde (2^d%81)) (v : origen (2^d) x k%3≠0) :
    P (t+16*q) (origen (2^d) x k) := by
  apply todas g f p u c a h 16
  apply cubre (Nat.mod_lt _ (by decide)) (unidad d)
  · rw [mul_comm]
    exact (compara ..).mpr l
  rw [residuos (by decide : 3∣81)]
  exact v

theorem unidades (g : Estable R) (f : Nivel R (128*2^d))
    (c : Tres R P q) (a : Crece P) (h : Tramo P (128*2^d) t)
    (p : i%2^d≠0) (l : i<borde (2^d%81)*2^d) (v : i%3≠0) : P (t+16*q) i := by
  have z : 0<2^d := by positivity
  have b := marca_u g f (Nat.pos_of_ne_zero p) (Nat.mod_lt _ z) c a h
    ((Nat.div_lt_iff_lt_mul z).mpr l)
  rw [origen,Nat.mod_add_div] at b
  exact b v

theorem caja (d : ℕ) : borde (2^d%81)=if (128*2^d)%3=1 then 384 else 260 := by
  rw [borde,Nat.mod_mod_of_dvd _ (by decide : 3∣81)]
  split_ifs <;> omega

end CodexBAvocetasLosResiduosUnidadPorEncimaDelCorte
#print axioms CodexBAvocetasLosResiduosUnidadPorEncimaDelCorte.marca_u
#print axioms CodexBAvocetasLosResiduosUnidadPorEncimaDelCorte.unidades
#print axioms CodexBAvocetasLosResiduosUnidadPorEncimaDelCorte.caja
