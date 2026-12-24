import CodexBAvocetasUnaDistanciaProduceUnEncuentroEnElUltimoPasoDelRival

/- Codex B · R1954 · Avocetas. Cualquier columna con guía de largo H menos uno y rama inversa de largo H más uno, por encima del borde, decide los plazos uniformes. Sólo se pregunta por el último instante rival. -/
namespace CodexBAvocetasUnaSolaColumnaUnRelojExactoYUnOrigenLibreDeEleccion
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro)
open CodexBAvocetasUnaLlegadaDeCadaLadoDelOrigen (orden)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa)
open CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva (entra)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior bajo perfil Extremo)
open CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas (preparados retrocede)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (Plazos)
open CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos (corta firme)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (escala Franja)
open CodexBAvocetasDosPasosFijanElRestoDeLaGuia (recorte)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela iguala_pesos)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso Falla)
open CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio (cuando)
open CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto (Junta misma)
open CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos (representada)
open CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado (Escapa)
open CodexBAvocetasProlongarLaRamaInversaConLaGuiaDirecta (prolonga)
open CodexBAvocetasLaMismaPruebaProtegeElRectanguloDeLosDosRelojes (fuerza)
open CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna (Dos)
open CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes (exacto)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasEnElMayorInversoEmpiezaLaGuiaDirecta (peso_del_corte fase_del_corte ancla)
open CodexBAvocetasUnaDistanciaProduceUnEncuentroEnElUltimoPasoDelRival (mismo_perfil coloca encuentro)

theorem fin (e : Escapa H) (v : Dos (H-1) (H+1) n) (g : borde H<n) :
    ∃d<H,Activa (H-d) ∧ Cita n d H := by
  obtain ⟨L,j,l,_,a,α,u,w,h⟩ := e
  obtain ⟨i,t,p,q⟩ := ancla w
  let d := H-1-i
  have r : H=i+d+1 := by unfold d;omega
  have b := retrocede v.2 (show i+2≤H+1 by omega)
  have z := corta v.1 (show d≤H-1 by omega)
  have y : borde (i+d+1)<n := by rw [←r];exact g
  have f := encuentro p b z q (by omega) (show Junta L u j from ⟨h.1,h.2.1⟩) (by omega) y
  exact ⟨d,by omega,by rw [show H-d=i+1 by omega];exact p,by rw [←r] at f;exact f⟩

theorem ultimo (v : Dos (H-1) (H+1) n) (g : borde H<n) :
    Escapa H ↔ ∃d<H,Activa (H-d) ∧ Cita n d H := by
  refine ⟨fun e=>fin e v g,?_⟩
  rintro ⟨d,t,_,b⟩
  exact fuerza v.1 v.2 g ⟨d,by omega,H,le_rfl,b⟩

theorem muestra (v : Dos (H-1) (H+1) n) (g : borde H<n) :
    Plazos H ↔ ∃d<H,Cita n d H := by
  rw [(exacto H).1]
  constructor
  · intro e
    obtain ⟨d,t,_,b⟩ := fin e v g
    exact ⟨d,t,b⟩
  rintro ⟨d,t,b⟩
  exact fuerza v.1 v.2 g ⟨d,by omega,H,le_rfl,b⟩

theorem equivalente (v : Dos (H-1) (H+1) n) (g : borde H<n) :
    Plazos H ↔ Dentro n (H-1) H := by
  refine ⟨fun p=>?_,fun t=>(exacto H).1.mpr (fuerza v.1 v.2 g t)⟩
  obtain ⟨d,a,r⟩ := (muestra v g).mp p
  exact ⟨d,by omega,H,le_rfl,r⟩

end CodexBAvocetasUnaSolaColumnaUnRelojExactoYUnOrigenLibreDeEleccion
#print axioms CodexBAvocetasUnaSolaColumnaUnRelojExactoYUnOrigenLibreDeEleccion.fin
#print axioms CodexBAvocetasUnaSolaColumnaUnRelojExactoYUnOrigenLibreDeEleccion.ultimo
#print axioms CodexBAvocetasUnaSolaColumnaUnRelojExactoYUnOrigenLibreDeEleccion.muestra
#print axioms CodexBAvocetasUnaSolaColumnaUnRelojExactoYUnOrigenLibreDeEleccion.equivalente
