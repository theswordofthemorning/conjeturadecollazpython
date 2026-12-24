import CodexBAvocetasElPasoDeUnaRamaAltaALaOtra

/- Codex B · R1280 · Avocetas. Si D es uno módulo tres, una vuelta por la pareja alta y las posiciones unitarias cubren cada x con 3x menor que 8D. -/
namespace CodexBAvocetasHastaOchoTerciosEnLosPisosPares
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

theorem nuevo (a : D%3=1) (l : 3*i<2*D) :
    (3*i+1)/2<D ∧ (2*D+(3*i+1)/2)%3≠0 ∨ i%2=0 := by omega

theorem extiende (v : 8≤d) (f : Nivel (Alternativa t q) (2^d))
    (p : 1≤q) (h : Tramo Final (2^d) t) (u : 2^d%3=1)
    (a : 0<x) (b : 3*x<8*2^d) : Final (t+16*q+1+q+1) x := by
  by_cases l : x<2^(d+1)
  · exact creciente (by omega : t+16*q≤t+16*q+1+q+1) (duplica f v p h _ a l)
  rw [pow_succ] at l
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*2^d≤x)
  by_cases z : i%2=0
  · apply creciente (by omega : t+16*q+1≤t+16*q+1+q+1)
    exact mitad v f p h a (by omega) (by omega)
  obtain ⟨r,s⟩ := (nuevo u (by omega : 3*i<2*2^d)).resolve_right z
  apply empuja f z r (by omega)
  exact amplia v f p h (by omega) (by omega) s (Or.inl ⟨u,by omega⟩)

end CodexBAvocetasHastaOchoTerciosEnLosPisosPares
#print axioms CodexBAvocetasHastaOchoTerciosEnLosPisosPares.nuevo
#print axioms CodexBAvocetasHastaOchoTerciosEnLosPisosPares.extiende
