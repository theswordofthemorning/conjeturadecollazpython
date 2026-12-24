import CodexBAvocetasSiUnaDistanciaFuncionaBastaElMismoRelojRivalParaTodoPresupuesto

/- Codex B · R1939 · Avocetas. A reloj rival fijo coinciden la existencia de una llegada sin retraso en una guía y la existencia de plazos propios uniformes para cada pérdida fija. Basta la sola banda de dos novenos para la vuelta. -/
namespace CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes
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

def Uniforme (H : ℕ) := ∃D M,∀d,M≤d → ∀n,1<n →
  Ras d n → Dentro n D H

theorem una (p : Plazos H) : Uniforme H := by
  obtain ⟨D,M,z⟩ := p 2 (by decide)
  refine ⟨D,M+2,fun d l n a h=>?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤d)
  rw [add_comm] at h
  exact z i (by omega) n a (2/9) (by norm_num) (dos h)

theorem necesarias (p : Uniforme H) : Escapa H := by
  obtain ⟨D,M,z⟩ := p
  obtain ⟨n,u,v⟩ := arbitraria (D+M) (H+1) (max 1 (borde H))
  have r := z _ (by omega : M≤D+M) n (by omega) v.1
  exact CodexBAvocetasLaMismaPruebaProtegeElRectanguloDeLosDosRelojes.fuerza (corta v.1 (by omega)) v.2 (by omega) r

theorem exacto (H : ℕ) :
    (Plazos H ↔ Escapa H) ∧ (Uniforme H ↔ Escapa H) ∧
      (Plazos H ↔ CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado.Real H) := by
  have e : Plazos H ↔ Escapa H := ⟨fun p=>necesarias (una p),plazos⟩
  exact ⟨e,⟨necesarias,fun p=>una (plazos p)⟩,e.trans CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado.real.symm⟩

theorem atajo : ConAtajo ↔ ∃H,Plazos H := by
  rw [CodexBAvocetasUnaSolaDistanciaAdmisibleDecideTodosLosHorizontesGrandes.exacta]
  constructor
  · rintro ⟨j,L,a,α,n,w,b⟩
    have v := (CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis.intervalo w b).2
    exact ⟨L+1,plazos ⟨L,j,le_rfl,by omega,a,α,n,w,b⟩⟩
  rintro ⟨H,t⟩
  obtain ⟨L,j,_,_,b⟩ := (exacto H).1.mp t
  exact ⟨j,L,b⟩

end CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes
#print axioms CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes.una
#print axioms CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes.necesarias
#print axioms CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes.exacto
#print axioms CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes.atajo
