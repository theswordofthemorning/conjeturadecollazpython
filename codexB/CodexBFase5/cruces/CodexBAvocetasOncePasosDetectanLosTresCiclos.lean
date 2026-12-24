import CodexBAvocetasLasDosParidadesDelDiez

/- Codex B · R1128 · Avocetas. El mapa reflejado entra en uno de los tres ciclos si y sólo si en la columna que queda a esa distancia del borde las dos parejas aciertan infinitas veces a plazo d más once. -/
namespace CodexBAvocetasOncePasosDetectanLosTresCiclos
open Salidas (iterar)
open CodexBAvocetasReflejo (menos retro vivo)
open CodexBAvocetasPesoReflejado (cuenta)
open CodexBAvocetasLevantarElReflejo (partir)
open CodexBAvocetasLasDosEscalasDelReflejo (escala)
open CodexBAvocetasElFinalVistoDesdeElOtroExtremo (ramas lista)
open CodexBAvocetasTodoElRelojEnLaLlegada (tableroK)
open CodexBAvocetasLaTablaDelBordeDerecho (tabla muestra fila equivale estable)
open CodexBAvocetasLaVueltaDelTresEntrePotenciasDeDos (vuelta fase vuelve)
open CodexBAvocetasLaVueltaDeUnaDistancia (Vuelve avanza vuelta_pos restaura repite)
open CodexBAvocetasDosAciertosConUnaDistancia (Testigo Tantas marcas corto orden pocas todas)
open CodexBAvocetasCuantosAciertosObliganARepetir (criterio exitos limite por_cantidad)
open CodexBAvocetasLaPeriodicidadDeLaRespuesta (Periodica con_vuelta ninguna periodica)
open CodexBAvocetasUnPeriodoParaTodasLasDistancias (EnCiclo Comun origen multiplo finitos desde_ciclo universal)
open CodexBAvocetasElCuartoDeLaEscalaBinaria (filtro)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
attribute [local irreducible] CodexBAvocetasReflejo.retro CodexBAvocetasPesoReflejado.cuenta
variable {a b c d e h i j k l m n p q r s t u v w x y z H W L M N P : ℕ}
open CodexBAvocetasComprobarSoloLosMinimos (Minimos conmuta pertenece retrocede cero comun)
open CodexBAvocetasTreintaYTresVueltas (escoge uno)
open CodexBAvocetasLosCiclosDeLasPrimerasFases (desciende baja minimos ciclos quince dentro)
open CodexBAvocetasDecision (acierta)
open CodexBAvocetasElBordeVuelveEnUnMapaFinito (extremo)
open CodexBAvocetasDesdeLaTerceraAltura (siete_desde ocho_desde nueve_desde)
open CodexBAvocetasLasTresListasDelReflejo (entra Tres quince_solo)
open CodexBAvocetasElegirElPesoEnUnCiclo (faseT coincide elegida mas sigue)
open CodexBAvocetasLasDosParidadesDelDiez (cinco par impar)

theorem diecisiete (h : 0<k) (g : entra k 17) : Tantas k 11 := by
  obtain ⟨a,l⟩ := g
  have z : retro (a+5) k=41 := by rw [(partir ..).1,l];decide +kernel
  let n := 439*(561-cuenta (a+5) k%512)
  apply elegida (t:=11) (n:=n) (e:=49) h (by decide) z (by decide : 0<11) (by decide +kernel)
  · rw [show cuenta 11 41=7 by decide +kernel]
    change (cuenta (a+5) k+n*7)%512=49%512
    unfold n
    omega
  decide +kernel

theorem once (h : 0<k) : Tantas k 11 ↔ Tres k := by
  refine ⟨CodexBAvocetasLasTresListasDelReflejo.necesaria h (by decide) le_rfl,?_⟩
  rintro (g|g|g)
  · exact mas (sigue h g) (by decide)
  · exact cinco h g
  exact diecisiete h g

theorem progresion (h : 0<k) :
    Tres k ↔ ∃ a P, 0<P ∧ k<2^a ∧ ∀ m, tableroK (a+P*m) k 11=true := by
  rw [←once h,CodexBAvocetasLaPeriodicidadDeLaRespuesta.racha h (by decide)]

theorem universal :
    (∀ k>0, Tantas k 11) ↔ (∀ k>0, Tres k) := by
  exact ⟨fun b _ h=>(once h).mp (b _ h),fun b _ h=>(once h).mpr (b _ h)⟩

end CodexBAvocetasOncePasosDetectanLosTresCiclos
#print axioms CodexBAvocetasOncePasosDetectanLosTresCiclos.diecisiete
#print axioms CodexBAvocetasOncePasosDetectanLosTresCiclos.once
#print axioms CodexBAvocetasOncePasosDetectanLosTresCiclos.progresion
#print axioms CodexBAvocetasOncePasosDetectanLosTresCiclos.universal
