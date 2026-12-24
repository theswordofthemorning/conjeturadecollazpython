import CodexBAvocetasLaExcepcionSePuedeElegirConPerdidaCero

/- Codex B · R1941 · Avocetas. Para un reloj rival H fijo, cubrir todos los máximos de una sola altura, con plazo propio esa altura y una posible cota inferior de origen, equivale a dar plazos uniformes para cada presupuesto. -/
namespace CodexBAvocetasUnSoloLargoCubiertoEnLosMaximosSuficiente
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

def Cubre (H : ℕ) := ∃d B,∀n,B<n → Extrema d n → Dentro n d H
def Techo (H : ℕ) := ∃d,∀n,1<n → Ras d n → Dentro n d H

theorem una_altura (p : Uniforme H) : Techo H := by
  obtain ⟨D,M,t⟩ := p
  refine ⟨D+M,fun n a v=>?_⟩
  obtain ⟨d,b,r⟩ := t (D+M) (by omega) n a v
  exact ⟨d,by omega,r⟩

theorem suficiente (p : Techo H) : Cubre H := by
  obtain ⟨d,t⟩ := p
  exact ⟨d,1,fun n u h=>t n u h.1⟩

theorem necesita (p : Cubre H) : Escapa H := by
  obtain ⟨d,B,v⟩ := p
  by_contra t
  obtain ⟨n,u,h,_,r⟩ := maximo t d B
  exact r (v n u h)

theorem imposibles (p : CodexBAvocetasTreintaYDosMillonesDePasosDelRival.conjunto) (v : H≤32000011) :
    ¬Cubre H ∧ ¬Techo H ∧ ¬Uniforme H ∧ ¬Plazos H := by
  have h : ¬Escapa H := limpio p (by decide) (by omega)
  have b : ¬Cubre H := fun t=>h (necesita t)
  have a : ¬Techo H := fun t=>b (suficiente t)
  exact ⟨b,a,fun t=>a (una_altura t),fun t=>h ((exacto H).1.mp t)⟩

end CodexBAvocetasUnSoloLargoCubiertoEnLosMaximosSuficiente
#print axioms CodexBAvocetasUnSoloLargoCubiertoEnLosMaximosSuficiente.una_altura
#print axioms CodexBAvocetasUnSoloLargoCubiertoEnLosMaximosSuficiente.suficiente
#print axioms CodexBAvocetasUnSoloLargoCubiertoEnLosMaximosSuficiente.necesita
#print axioms CodexBAvocetasUnSoloLargoCubiertoEnLosMaximosSuficiente.imposibles
