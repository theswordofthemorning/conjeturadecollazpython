import CodexBAvocetasUnaSolaColumnaUnRelojExactoYUnOrigenLibreDeEleccion

/- Codex B · R1955 · Avocetas. Los perfiles del lector se extraen de una sola trayectoria de dos veces el largo. En el centro acaba la rama inversa y empieza la guía de peso mínimo. -/
namespace CodexBAvocetasUnaSolaTrayectoriaDeLargoDobleParaTodasLasFases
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

def Centro (M u : ℕ) := (∀i≤M,peso i u=perfil M i) ∧ Ras M (iterar M u)

theorem existe (M : ℕ) : ∃u<2^(M+M),Centro M u := by
  obtain ⟨a,_,v⟩ := CodexBAvocetasUnaPalabraParaCadaListaDePesos.realiza (CodexBAvocetasLaGuiaLeidaHaciaAtras.posible M)
  obtain ⟨b,_,w⟩ := CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo.existe M
  exact ⟨CodexBAvocetasUnirDosPalabrasDeParidades.junta M M a b,(CodexBAvocetasUnirDosPalabrasDeParidades.arma ..).1,
    fun i l=>(CodexBAvocetasUnirDosPalabrasDeParidades.inicial l M a b).trans (v i l),
    fun i l=>(CodexBAvocetasUnirDosPalabrasDeParidades.ultimo l M a b).trans (w i l)⟩

def fila (M i u : ℕ) := iterar (M-i) u

theorem lado (h : Centro M u) (b : i≤M) (a : Activa (i+1)) :
    Franja (escala i) M (fila M i u) := by
  have t : ∀j≤ i,peso j (fila M i u)=perfil i j := fun _ v=>desde h.1 b v
  have e : iterar i (fila M i u)=iterar M u := by rw [fila,←sumar,Nat.sub_add_cancel b]
  have r := (prolonga t e (corta h.2 (Nat.sub_le M i)) a).1
  rwa [Nat.add_sub_of_le b] at r

theorem lee (h : Centro M u) (v : Franja α L x) (b : L≤M) (t : Junta L x j) :
    ∃i≤L,Activa (i+1) ∧ Junta M (fila M i u) j := by
  obtain ⟨i,p,a,w⟩ := ancla v
  exact ⟨i,p,a,extiende ((misma w (lado h (p.trans b) a) b).mp t) b⟩

end CodexBAvocetasUnaSolaTrayectoriaDeLargoDobleParaTodasLasFases
#print axioms CodexBAvocetasUnaSolaTrayectoriaDeLargoDobleParaTodasLasFases.existe
#print axioms CodexBAvocetasUnaSolaTrayectoriaDeLargoDobleParaTodasLasFases.lado
#print axioms CodexBAvocetasUnaSolaTrayectoriaDeLargoDobleParaTodasLasFases.lee
