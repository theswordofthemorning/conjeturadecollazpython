import CodexBLaPruebaFinitaPorRelevos

/- Codex B · R478. En una progresión, la clausura a tiempo variable para cada muestra excluye todas las fugas. Con cualquier tiempo fijado de antemano el resto crece sin límite. -/
namespace CodexBDosOrdenesDeLosLimites
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBLaPrimeraUveEntreTodosLosDesfases (Comun)
open CodexBLasUvesAntesDeTodaVuelta (SinVuelta alinea)
open CodexBUnaUveMenosQueSemillas (Viajeros uves simetria)
open CodexBLaRelacionDePrimerEncuentro (Juntas previa)
open CodexBElPrecioDeUnCicloDesconocido (Periodico corte propiedades invierte)
open CodexBUnaCajaEnCualquierAltura (Caja Mucho alto bajo)
open CodexBLosPesosEnUnaSolaCoordenada (sitio sitio_menor llegan)
open CodexBLaCotaQueViajaConElIntervalo (junta_cotas traslada)
open CodexBElDeficitQueNuncaDisminuye (grupos total crece)
open CodexBContarAristasEnLugarDeParejas (bifurca enlaces finales es_bifurca)
open CodexBDeCadaAristaASuOrigen (pasos destino sale llega visita ultima frontera conserva)
open CodexBLaPrimeraUveAntesDeLaFecha (Admisibles Pronta certeza detecta exacta)
open CodexBLasUvesQueYaExistenEnLaVentana (para vistas abiertas hasta cabe seguros tiempo limite)
open CodexBNingunaPrimeraUveEsPeriodica (adelante previo libre ajeno solo_antes ninguno)
open CodexBSoloElCicloPuedeFingirUnaUve (candidatos salidas vueltas diagnostico residuo)
open CodexBCuantosDestinosEnCincoN (recta primera tempranas observadas)
open CodexBElMaximoEnUnaSolaProgresion (serie frente fila pertenece empieza aumenta largo copia)
open CodexBTodosLosNuevesDelMapa (tramo salto cardinal son bloque proporcion)
open CodexBCopiaSimultanea (D Q A alza cabecera)
open CodexBCincoFechasDeAjuste (prolonga)
open CodexBElUltimoSaltoDeLaVentana (supera cima)
open CodexBUnExtremoPorCadaBloque (Cima punta inyectiva sale_sola)
open CodexBElMinimoDeSalidasQueSiempreQueda (espacio muestra cantidad viajeros muchas quedan estrictas necesarias)
open CodexBComoSeParteUnaClase (Repite)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm LlegaA1 llega_a_1_iff Collatz)
open CodexBLasSalidasSonLaCapaNueva (puntos Alcance antes inclusion suma capa fecha unica anterior baja nuevas volumen)
open CodexBElUltimoRelevoDeLaMuestra (cerrado completo sigue candidatos_todos relevo)
open CodexBElAnchoQuePermanece (Minima nivel ancho minimo menor alcanza despues umbral alineacion)
open CodexBCadaEscapeCruzaTodasLasCapas (Escapa invariante cruce atraviesa nace sin_vuelta unicos)
open CodexBUnaSalidaPorCadaClaseQueEscapa (Ajenas Incluye Divergen Exacta cualquier_capa vienen criterio monotona resultado nulo finito)
open CodexBElMapaCompletoDeLasCandidatas (Todas monotonia mismas plena vistas_todas numero dos_partes)
open CodexBCadaCandidataPeriodicaEsUnaEntrada (Entrada presente propaga previo_en entra clasifica)
open CodexBElPeriodoCabeEnElGrafo (Gira acotada)
open CodexBLaPruebaFinitaPorRelevos (Certifica solo_dos aparece termina)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M : ℕ} {C S A B Z : Finset ℕ}
set_option maxHeartbeats 2450000


def SinFugas := ∀ x, 0<x → Repite x

theorem cubre (a : ℕ) (h : 0<m) (u : 0<x) :
    ∃ N, ∀ M≥N, ∃ y∈tramo a m M, Identicos y x := by
  obtain ⟨i,g⟩ := copia a h u
  exact ⟨i+1,fun M l=>⟨_,mem_image.mpr ⟨i,mem_range.mpr l,rfl⟩,g⟩⟩

theorem sin_fugas (p : viajero a) (h : 0<m) :
    SinFugas ↔ ∀ N, ∃ k, salidas (tramo a m N) k=∅ := by
  constructor
  · intro t N
    exact finito.mpr (fun x l=>t x (by have := grande (son p m N x l);omega))
  intro t x u
  obtain ⟨N,w⟩ := cubre a h u
  obtain ⟨y,r,e⟩ := w N le_rfl
  by_contra g
  exact (invariante e).mpr g (finito.mp (t N) _ r)

theorem persiste (a : ℕ) (h : 0<m) (p : ¬SinFugas) :
    ∃ N, ∀ M≥N, ∀ k, 0<#(salidas (tramo a m M) k) := by
  unfold SinFugas at p
  push Not at p
  obtain ⟨x,u,w⟩ := p
  obtain ⟨N,e⟩ := cubre a h u
  refine ⟨N,fun M t k=>?_⟩
  obtain ⟨y,r,v⟩ := e M t
  exact ((CodexBUnaSalidaPorCadaClaseQueEscapa.positivo).mpr
    ⟨y,r,(invariante v).mpr w⟩).trans_le (menor _ k)

theorem decide (p : viajero a) (h : 0<m) :
    Collatz ↔ ∀ N, ∃ k, Certifica (tramo a m N) k := by
  constructor
  · intro c N
    exact (termina (son p m N)).mpr (fun x l=>c x (by have := grande (son p m N x l);omega))
  intro g x u
  obtain ⟨N,w⟩ := cubre a h u
  obtain ⟨y,r,e⟩ := w N le_rfl
  have v := (termina (son p m N)).mp (g N) y r
  exact (llega_a_1_iff x).mpr (identicos_trans (identicos_symm e) ((llega_a_1_iff y).mp v))

theorem fijo (a b h i M : ℕ) :
    ∃ N, ∀ L≥N, M≤#(salidas (muestra a b h L) i) := by
  let k := i+2*D b+1
  refine ⟨espacio k*M,fun L l=>?_⟩
  exact (muchas a h (by unfold k;omega : 2*D b<k) l).trans
    (baja _ (by unfold k;omega : i≤D b+k))

end CodexBDosOrdenesDeLosLimites
#print axioms CodexBDosOrdenesDeLosLimites.cubre
#print axioms CodexBDosOrdenesDeLosLimites.sin_fugas
#print axioms CodexBDosOrdenesDeLosLimites.persiste
#print axioms CodexBDosOrdenesDeLosLimites.decide
#print axioms CodexBDosOrdenesDeLosLimites.fijo
