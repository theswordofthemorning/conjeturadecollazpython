import CodexBAvocetasUnSoloLargoCubiertoEnLosMaximosSuficiente

/- Codex B · R1942 · Avocetas. Los plazos uniformes con reloj rival H equivalen a una sola reunión de la clase con perfil por ambos lados, por encima del borde del rival. También equivalen a cubrir todos los máximos de un largo. -/
namespace CodexBAvocetasUnaSolaCitaEnLaClaseDificilSeriaSuficiente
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

def Una (H : ℕ) := ∃D n,borde H<n ∧ Dos D (H+1) n ∧ Dentro n D H

theorem testigo (H : ℕ) : Plazos H ↔ Una H := by
  constructor
  · intro p
    obtain ⟨D,t⟩ := una_altura (una p)
    obtain ⟨n,u,v⟩ := arbitraria D (H+1) (max 1 (borde H))
    exact ⟨D,n,by omega,v,t n (by omega) v.1⟩
  rintro ⟨D,n,u,h,z⟩
  exact plazos (CodexBAvocetasLaMismaPruebaProtegeElRectanguloDeLosDosRelojes.fuerza h.1 h.2 u z)

theorem maximos (H : ℕ) : (Plazos H ↔ Cubre H) ∧ (Plazos H ↔ Techo H) := by
  have p : Plazos H → Techo H := fun t=>una_altura (una t)
  exact ⟨⟨fun t=>suficiente (p t),fun t=>plazos (necesita t)⟩,
    ⟨p,fun t=>plazos (necesita (suficiente t))⟩⟩

theorem minimo (p : CodexBAvocetasTreintaYDosMillonesDePasosDelRival.conjunto)
    (v : H≤32000011) (d B : ℕ) :
    ∃n,B<n ∧ Extrema d n ∧ En d 0 n ∧ ¬Dentro n d H :=
  maximo (limpio p (by decide) (by omega)) d B

end CodexBAvocetasUnaSolaCitaEnLaClaseDificilSeriaSuficiente
#print axioms CodexBAvocetasUnaSolaCitaEnLaClaseDificilSeriaSuficiente.testigo
#print axioms CodexBAvocetasUnaSolaCitaEnLaClaseDificilSeriaSuficiente.maximos
#print axioms CodexBAvocetasUnaSolaCitaEnLaClaseDificilSeriaSuficiente.minimo
