import CodexBAvocetasAritmeticaDeUnSoloRelojEnLaTrayectoriaDoble

/- Codex B · R1957 · Avocetas. Cada casilla sólo compara la visita final y el peso. Las dos entradas se leen en el bloque binario de largo M y en su traslación por la distancia. No se inspeccionan desigualdades intermedias. -/
namespace CodexBAvocetasUnaMatrizDeIgualdadesDecideTodosLosPresupuestos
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
open CodexBAvocetasUnaSolaColumnaUnRelojExactoYUnOrigenLibreDeEleccion (fin ultimo muestra equivalente)
open CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas (desde)
open CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto (extiende reduce)
open CodexBAvocetasUnRectanguloVacioEnTodaLaProgresionDesdeCiertaAltura (arbitraria)
open CodexBAvocetasUnaSolaTrayectoriaDeLargoDobleParaTodasLasFases (Centro existe fila lado lee)
open CodexBAvocetasAritmeticaDeUnSoloRelojEnLaTrayectoriaDoble (hallazgo sirve necesario suficiente)

theorem prueba (h : Centro M u) : Plazos (M+1) ↔ hallazgo M u :=
  (exacto _).1.trans ⟨necesario h,suficiente h⟩

theorem sin_filtro (h : Centro M u) :
    Plazos (M+1) ↔ ∃i≤M,Activa (i+1) ∧ ∃j,j%3=1 ∧ Junta M (fila M i u) j := by
  constructor
  · intro t
    obtain ⟨i,b,a,j,p,_,w⟩ := (prueba h).mp t
    exact ⟨i,b,a,j,by omega,w⟩
  rintro ⟨i,b,a,j,t,w⟩
  exact (exacto _).1.mpr (sirve (lado h b a) b a w t)

theorem recorta (h : Centro M u) :
    Plazos (M+1) ↔ ∃i≤M,Activa (i+1) ∧
    ∃j≤3*M/8,j%6=4 ∧ Junta M (fila M i u%2^M) j := by
  rw [prueba h]
  constructor
  · rintro ⟨i,b,a,j,t,l,v⟩
    exact ⟨i,b,a,j,by omega,t,(reduce ..).mp v⟩
  rintro ⟨i,b,a,j,l,t,v⟩
  exact ⟨i,b,a,j,t,by omega,(reduce ..).mpr v⟩

end CodexBAvocetasUnaMatrizDeIgualdadesDecideTodosLosPresupuestos
#print axioms CodexBAvocetasUnaMatrizDeIgualdadesDecideTodosLosPresupuestos.prueba
#print axioms CodexBAvocetasUnaMatrizDeIgualdadesDecideTodosLosPresupuestos.sin_filtro
#print axioms CodexBAvocetasUnaMatrizDeIgualdadesDecideTodosLosPresupuestos.recorta
