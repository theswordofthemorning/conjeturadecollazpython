import CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes

/- Codex B · R1940 · Avocetas. En cada largo de guía se consigue un máximo exacto con la misma rama inversa. Si falla el examen, quedan orígenes arbitrariamente altos de pérdida cero sin reunión dentro de ambos plazos. -/
namespace CodexBAvocetasLaExcepcionSePuedeElegirConPerdidaCero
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

theorem cero (v : Extrema d n) : En d 0 n :=
  ⟨CodexBAvocetasElUltimoPasoQueHaceMayorElSumando.previa v.1,by rw [cumbre v,sub_self]⟩

theorem alterna (v : Dos D L n) (p : iterar D n%2≠1) :
    Extrema D (n+CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna.paso D L) ∧
      CodexBAvocetasLaGuiaLeidaHaciaAtras.Extremo L (n+CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna.paso D L) := by
  have t := CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna.desplaza v 1
  rw [mul_one] at t
  refine ⟨⟨t.1,?_⟩,t.2⟩
  rw [CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna.paso,(alzar ..).1,←pow_add]
  have a := CodexBAvocetasLaFirmaDelSufijo.impar (peso D n+CodexBAvocetasLaGuiaLeidaHaciaAtras.inferior L)
  omega

theorem elevada (D L B : ℕ) :
    ∃n,B<n ∧ Extrema D n ∧ CodexBAvocetasLaGuiaLeidaHaciaAtras.Extremo L n := by
  obtain ⟨n,p,v⟩ := arbitraria D L B
  by_cases t : iterar D n%2=1
  · exact ⟨n,p,⟨v.1,t⟩,v.2⟩
  exact ⟨n+CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna.paso D L,by omega,alterna v t⟩

theorem maximo (z : ¬Escapa H) (d B : ℕ) :
    ∃n,B<n ∧ Extrema d n ∧ En d 0 n ∧ ¬Dentro n d H := by
  obtain ⟨n,p,v,t⟩ := elevada d (H+1) (max B (borde H))
  exact ⟨n,by omega,v,cero v,rectangulo z v.1 t (by omega)⟩

end CodexBAvocetasLaExcepcionSePuedeElegirConPerdidaCero
#print axioms CodexBAvocetasLaExcepcionSePuedeElegirConPerdidaCero.cero
#print axioms CodexBAvocetasLaExcepcionSePuedeElegirConPerdidaCero.alterna
#print axioms CodexBAvocetasLaExcepcionSePuedeElegirConPerdidaCero.elevada
#print axioms CodexBAvocetasLaExcepcionSePuedeElegirConPerdidaCero.maximo
