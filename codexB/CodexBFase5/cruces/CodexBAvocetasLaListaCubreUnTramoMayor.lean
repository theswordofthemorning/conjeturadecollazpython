import CodexBAvocetasElIntervaloQueSeRecuperaEnCadaAltura

/- Codex B · R1284 · Avocetas. El máximo intervalo recuperado por la propagación ampliada también se obtiene de la lista reducida y de la pareja única con plazo fijo. -/
namespace CodexBAvocetasLaListaCubreUnTramoMayor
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
open CodexBAvocetasUnaFranjaEnLosPisosImpares (todos)
open CodexBAvocetasElIntervaloQueSeRecuperaEnCadaAltura (Ancho impar_o_par llega contiene)
open CodexBAvocetasLaListaDeAntecesores (tablero_menor completa)
open CodexBAvocetasDosAntecesoresDelPisoInferior (Reducida)
open CodexBAvocetasInduccionDesdeLasDosSalidas (alternativa)
open CodexBAvocetasElMismoPlazoConMenosPreguntas (llegada)
open CodexBAvocetasElPlazoDeLaListaDeFirmas (total formula)
open CodexBAvocetasUnaParejaEnLugarDeDos (Superior arriba reloj)
open CodexBAvocetasReunionOEntradaEnElCiclo (Alternativa)

theorem pareja_alta (v : 8≤d) (f : Nivel (Una q) (2^d)) (a : 0<x) (b : Ancho (2^d) x) :
    ∃j, iterar j x=1 := by
  have l := CodexBAvocetasCadaRamaAltaTieneCompania.transfiere (d:=d)
    (CodexBAvocetasCadaRamaAltaTieneCompania.debilita (q:=q+1)
      (fun i p e=>CodexBAvocetasCopias.amplia (f i p e) (by omega))) (by omega)
  have h : Tramo Final (2^d) (CodexBAvocetasLaInduccionPorAlturas.tiempo d (q+1) 80) :=
    fun i p e=>l i p (e.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ d)))
  have g : Nivel (Alternativa (CodexBAvocetasLaInduccionPorAlturas.tiempo d (q+1) 80)
      (q+1)) (2^d) := fun i p e=>Or.inl (CodexBAvocetasCopias.amplia (f i p e) (by omega))
  obtain ⟨j,_,u⟩ := a_uno (llega v g (by omega) h a b)
  exact ⟨j,u⟩

theorem franja (v : 8≤d) (f : Reducida d q)
    (a : 0<x) (b : Ancho (2^d) x) : Final (total q d+1+d*(q+d)) x := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤d by omega)
  have h := llegada (CodexBAvocetasDosAntecesoresDelPisoInferior.previa f
    (by omega : n≤1+n))
  rw [add_comm 1 n] at f v b ⊢
  have w : Tramo Final (2^(n+1)) (total q n+(n+1)) :=
    fun i t l=>creciente (by omega) (h i t l)
  have z := alternativa h f
  have e := llega v (t:=total q n+(n+1)) (q:=q+(n+1)) z (by omega) w a b
  rw [total,ite_eq_right (by omega : ¬n+1≤7)]
  exact e

end CodexBAvocetasLaListaCubreUnTramoMayor
#print axioms CodexBAvocetasLaListaCubreUnTramoMayor.pareja_alta
#print axioms CodexBAvocetasLaListaCubreUnTramoMayor.franja
