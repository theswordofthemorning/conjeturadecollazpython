import CodexBAvocetasUnTritoMenosPorVuelta

/- Codex B · R1282 · Avocetas. El consumo de tritos extiende la cobertura de las unidades hasta todos los números del primer tramo adicional. -/
namespace CodexBAvocetasUnaFranjaEnLosPisosImpares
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
open CodexBAvocetasElPasoDeUnaRamaAltaALaOtra (lleva trae impar empuja)
open CodexBAvocetasHastaOchoTerciosEnLosPisosPares (extiende)
open CodexBAvocetasUnTritoMenosPorVuelta (inverso consume transfiere)

theorem lazo (v : 8≤d) (f : Nivel (Alternativa t q) (2^d))
    (p : 1≤q) (h : Tramo Final (2^d) t) (u : 2^d%3=2) (l : 32*i<2^d)
    (g : ¬3^k∣i+1) : Final (t+16*q+1+k*q) (2*2^d+i) := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero] at g
    exact False.elim (g (one_dvd _))
  | succ k ih =>
    by_cases a : (2*2^d+i)%3=0
    · obtain ⟨j,b,c,y,r⟩ := inverso u a
      have e := ih (by omega : 32*j<2^d) (consume y g)
      rw [Nat.succ_mul k q,←add_assoc]
      exact transfiere f (by omega) (by omega) r (by omega) e
    apply creciente (by omega : t+16*q+1≤t+16*q+1+(k+1)*q)
    exact amplia v f p h (by omega) (by omega) a (Or.inr (by omega))

theorem todos (v : 8≤d) (f : Nivel (Alternativa t q) (2^d))
    (p : 1≤q) (h : Tramo Final (2^d) t) (u : 2^d%3=2)
    (a : 0<x) (b : 32*x<65*2^d) : Final (t+16*q+1+d*q) x := by
  rcases lt_or_ge x (2*2^d) with z|z
  · apply creciente (by omega : t+16*q≤t+16*q+1+d*q)
    exact duplica f v p h x a (by rw [pow_succ];omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le z
  apply lazo v f p h u (by omega)
  intro g
  have r := Nat.le_of_dvd (show 0< i+1 by omega) g
  have s : 2^d<3^d := Nat.pow_lt_pow_left (by decide) (by omega)
  omega

end CodexBAvocetasUnaFranjaEnLosPisosImpares
#print axioms CodexBAvocetasUnaFranjaEnLosPisosImpares.lazo
#print axioms CodexBAvocetasUnaFranjaEnLosPisosImpares.todos
