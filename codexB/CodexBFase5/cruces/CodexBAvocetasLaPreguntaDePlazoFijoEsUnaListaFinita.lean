import CodexBAvocetasUnaSolaCitaEnLaClaseDificilSeriaSuficiente

/- Codex B · R1943 · Avocetas. Para todo H se reducen los plazos uniformes a un examen finito, sin límite de tamaño del origen ni de la trayectoria en la pregunta original. -/
namespace CodexBAvocetasLaPreguntaDePlazoFijoEsUnaListaFinita
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana decide_rectangulo)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite Ras)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa estricto)
open CodexBAvocetasElRitmoDeLasSegundasClases (no_juntas)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase rango positiva)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa)
open CodexBAvocetasLasDosOrientacionesNoPuedenCoincidir (reloj)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (Plazos ConAtajo)
open CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos (corta dos)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso Falla)
open CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto (Junta misma)
open CodexBAvocetasLaFaseQueQuedaDespuesDeUnaPausa (respira)
open CodexBAvocetasTodoPerfilAdmisibleVuelveEnLaGuiaDirecta (recurrente)
open CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado (Escapa)
open CodexBAvocetasLaMismaPruebaProtegeElRectanguloDeLosDosRelojes (rectangulo limpio)
open CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna (Dos)
open CodexBAvocetasUnRectanguloVacioEnTodaLaProgresionDesdeCiertaAltura (arbitraria)
open CodexBAvocetasElPrecioDeCadaPrefijoPorEncimaDelMinimo (defectos)
open CodexBAvocetasElOrigenDeTodaClaseConPocosCambiosCreceExponencialmente (todos)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay)
open CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto (cima cumbre En)
open CodexBAvocetasUnBloqueLibreDePosicionesDefectuosas (libre pocos_defectos)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}
variable {α β γ ω : ℚ}
open CodexBAvocetasParaUsarUnaDistanciaBastaUnaVentanaLimpia (Ventana pausa resto fase_local tramo)
open CodexBAvocetasLaMismaDistanciaSirveEnCadaBloqueSinDesvios (coloca Cabe dentro)
open CodexBAvocetasSiUnaDistanciaFuncionaBastaElMismoRelojRivalParaTodoPresupuesto (sin_defectos largo alto plazos)
open CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes (Uniforme una necesarias exacto atajo)
open CodexBAvocetasLaExcepcionSePuedeElegirConPerdidaCero (cero alterna elevada maximo)
open CodexBAvocetasUnSoloLargoCubiertoEnLosMaximosSuficiente (Cubre Techo una_altura suficiente necesita imposibles)
open CodexBAvocetasUnaSolaCitaEnLaClaseDificilSeriaSuficiente (Una testigo maximos minimo)

open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos (reducida representada)

def Candidato (L j n i : ℕ) := j%6=4 ∧ 8*j≤3*L ∧
  Franja (inversa i n) L n ∧ Paralela L n (n+j)

theorem finito (H : ℕ) : Escapa H ↔
    ∃L<H,∃j≤3*L/8,∃n<2^L,∃i≤L,Candidato L j n i := by
  constructor
  · rintro ⟨L,j,l,b,a,α,n,w,h⟩
    obtain ⟨p,q⟩ := reducida w h (Nat.mod_modEq n (2^L)).symm
    obtain ⟨i,v,t⟩ := representada p
    exact ⟨L,l,j,by omega,n%2^L,Nat.mod_lt _ (by positivity),i,v,a,b,t,q⟩
  rintro ⟨L,l,j,_,n,_,i,_,a,b,w,h⟩
  exact ⟨L,j,l,b,a,_,n,w,h⟩

theorem lista (H : ℕ) : Plazos H ↔
    ∃L<H,∃j≤3*L/8,∃n<2^L,∃i≤L,Candidato L j n i :=
  (exacto H).1.trans (finito H)

end CodexBAvocetasLaPreguntaDePlazoFijoEsUnaListaFinita
#print axioms CodexBAvocetasLaPreguntaDePlazoFijoEsUnaListaFinita.finito
#print axioms CodexBAvocetasLaPreguntaDePlazoFijoEsUnaListaFinita.lista
