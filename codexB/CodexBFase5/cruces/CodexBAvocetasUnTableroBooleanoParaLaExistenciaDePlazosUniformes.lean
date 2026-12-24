import CodexBAvocetasUnOrigenExplicitoParaLaTrayectoriaDoble

/- Codex B · R1960 · Avocetas. Para cada H positivo se decide la existencia de plazos propios uniformes mediante H filas y a lo sumo tres octavos de H más una columnas. Cada casilla compara un único instante. -/
namespace CodexBAvocetasUnTableroBooleanoParaLaExistenciaDePlazosUniformes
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
open CodexBAvocetasUnaMatrizDeIgualdadesDecideTodosLosPresupuestos (prueba sin_filtro recorta)
open CodexBAvocetasLaFirmaDelSufijo (partes impar)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (decide_pesos mismo_resto Posible)
open CodexBAvocetasEscribirUnaPalabraDePesosConUnBitPorPaso (extiende_bit escribe conserva corrige construye)
open CodexBAvocetasUnOrigenExplicitoParaLaTrayectoriaDoble (objetivo origen pesos posible centro unica)

def celda (M i j : ℕ) : Bool :=
  let x := fila M i (origen M)%2^M
  decide (2^(i+1)≤3^CodexBAvocetasSoloCuentanLosTritosDelRetraso.tritos (i+1) ∧ j%6=4 ∧ iterar M x=iterar M (x+j) ∧ peso M x=peso M (x+j))

def tabla (M : ℕ) : Bool :=
  (List.range (M+1)).any fun i=>(List.range (3*M/8+1)).any fun j=>celda M i j

theorem casilla (M i j : ℕ) : celda M i j=true ↔
    Activa (i+1) ∧ j%6=4 ∧ Junta M (fila M i (origen M)%2^M) j := by
  simp [celda,Junta,Activa]

theorem cobertura (M : ℕ) : tabla M=true ↔ Plazos (M+1) := by
  rw [recorta (centro M).2,tabla]
  simp only [List.any_eq_true,List.mem_range,Nat.lt_succ_iff,casilla]
  constructor
  · rintro ⟨i,b,j,t,a,v,w⟩
    exact ⟨i,b,a,j,t,v,w⟩
  rintro ⟨i,b,a,j,t,v,w⟩
  exact ⟨i,b,j,t,a,v,w⟩

end CodexBAvocetasUnTableroBooleanoParaLaExistenciaDePlazosUniformes
#print axioms CodexBAvocetasUnTableroBooleanoParaLaExistenciaDePlazosUniformes.casilla
#print axioms CodexBAvocetasUnTableroBooleanoParaLaExistenciaDePlazosUniformes.cobertura
