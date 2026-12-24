import CodexBAvocetasHastaOchoTerciosEnLosPisosPares

/- Codex B · R1281 · Avocetas. Cuando D es dos módulo tres, un múltiplo de tres en la rama dos lleva a otra columna con un factor de tres menos en el índice más uno. -/
namespace CodexBAvocetasUnTritoMenosPorVuelta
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

theorem inverso (h : D%3=2) (a : (2*D+i)%3=0) :
    ∃j, 0<j ∧ j< i ∧ 3*(j+1)=2*(i+1) ∧ T (2*D+j)=3*D+i := by
  have e : i%3=2 := by omega
  let j := (2*i-1)/3
  have u : j%2≠0 := by unfold j;omega
  refine ⟨j,?_,?_,?_,?_⟩
  · unfold j;omega
  · unfold j;omega
  · unfold j;omega
  rw [impar u]
  unfold j
  omega

theorem consume (f : 3*(j+1)=2*(i+1)) (v : ¬3^(k+1)∣i+1) : ¬3^k∣j+1 := by
  intro h
  apply v
  have a : 3^(k+1)∣2*(i+1) := by
    rw [←f,pow_succ']
    exact Nat.mul_dvd_mul_left _ h
  exact ((show Nat.Coprime 3 2 by decide).pow_left _).dvd_of_dvd_mul_left a

theorem transfiere (f : Nivel (Alternativa t q) D) (a : 0< i) (b : i<D)
    (r : T (2*D+j)=3*D+i) (l : t≤u) (h : Final u (2*D+j)) :
    Final (u+q) (2*D+i) := by
  apply trae f a b l
  rw [←r]
  simpa only [iterar] using delante h 1

end CodexBAvocetasUnTritoMenosPorVuelta
#print axioms CodexBAvocetasUnTritoMenosPorVuelta.inverso
#print axioms CodexBAvocetasUnTritoMenosPorVuelta.consume
#print axioms CodexBAvocetasUnTritoMenosPorVuelta.transfiere
