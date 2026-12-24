import CodexBAvocetasLosMultiplosDelModuloInferior

/- Codex B · R1279 · Avocetas. Si la pregunta se resuelve o si ambas ramas llegan al ciclo, basta conocer la llegada de una de ellas para obtener la de la otra. -/
namespace CodexBAvocetasElPasoDeUnaRamaAltaALaOtra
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
open CodexBAvocetasLosResiduosUnidadPorEncimaDelCorte (unidades caja)
open CodexBAvocetasLosMultiplosDelModuloInferior (por_dos mitad amplia)

theorem lleva (f : Nivel (Alternativa t q) D) (a : 0< i) (b : i<D) (l : t≤u)
    (h : Final u (2*D+i)) : Final (u+q) (3*D+i) := by
  rw [add_comm] at h
  rw [add_comm (3*D)]
  rcases f i a b with v|v
  · exact contacto h (cambia v)
  exact creciente (by omega) v.2

theorem trae (f : Nivel (Alternativa t q) D) (a : 0< i) (b : i<D) (l : t≤u)
    (h : Final u (3*D+i)) : Final (u+q) (2*D+i) := by
  rw [add_comm] at h
  rw [add_comm (2*D)]
  rcases f i a b with v|v
  · exact contacto h v
  exact creciente (by omega) v.1

theorem impar (p : i%2≠0) (D : ℕ) :
    T (2*D+i)=3*D+(3*i+1)/2 := by
  rw [T,ite_eq_right (by omega : (2*D+i)%2≠0)]
  omega

theorem empuja (f : Nivel (Alternativa t q) D) (p : i%2≠0) (b : (3*i+1)/2<D)
    (l : t≤u) (h : Final u (2*D+(3*i+1)/2)) : Final (u+q+1) (2*D+i) := by
  apply despues (h:=1)
  rw [iterar,iterar,impar p]
  exact lleva f (by omega) b l h

end CodexBAvocetasElPasoDeUnaRamaAltaALaOtra
#print axioms CodexBAvocetasElPasoDeUnaRamaAltaALaOtra.lleva
#print axioms CodexBAvocetasElPasoDeUnaRamaAltaALaOtra.trae
#print axioms CodexBAvocetasElPasoDeUnaRamaAltaALaOtra.impar
#print axioms CodexBAvocetasElPasoDeUnaRamaAltaALaOtra.empuja
