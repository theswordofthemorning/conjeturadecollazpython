import CodexBUnaSalidaPorCadaClaseQueEscapa

/- Codex B · R474. La primera capa mínima ya contiene toda la información de todas las V y de todas las candidatas de la muestra. -/
namespace CodexBElMapaCompletoDeLasCandidatas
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M : ℕ} {C S A B Z : Finset ℕ}
set_option maxHeartbeats 2450000


def Todas (S : Finset ℕ) (z : ℕ) := ∃ i, z∈candidatos S i

theorem monotonia (S : Finset ℕ) (p : i≤j) : candidatos S i⊆candidatos S j := by
  have t := inclusion S p
  intro z h
  rcases mem_union.mp h with l|l
  · obtain ⟨u,r⟩ := mem_inter.mp l
    exact mem_union_left _ (mem_inter.mpr ⟨u,image_mono T t r⟩)
  obtain ⟨x,u,y,v,d,r,w⟩ := es_bifurca.mp l
  exact mem_union_right _ (es_bifurca.mpr ⟨x,t u,y,t v,d,r,w⟩)

theorem mismas (p : Viajeros S) (u : Minima S k) (l : k≤j) :
    candidatos S k=candidatos S j := by
  apply eq_of_subset_of_card_le (monotonia S l)
  have := nuevas p k
  have := nuevas p j
  have := u j
  omega

theorem plena (p : Viajeros S) (u : Minima S k) : Todas S z ↔ z∈candidatos S k := by
  refine ⟨?_,fun l=>⟨_,l⟩⟩
  rintro ⟨i,l⟩
  rcases le_total i k with t|t
  · exact monotonia S t l
  rwa [mismas p u t]

theorem todas (p : Viajeros S) : z∈uves S ↔ Todas S z ∧ ¬Periodico z := by
  rw [CodexBLasUvesQueYaExistenEnLaVentana.todas]
  exact ⟨fun ⟨k,t⟩=>⟨⟨k,(diagnostico p).mp t |>.1⟩,((diagnostico p).mp t).2⟩,
    fun ⟨⟨k,h⟩,d⟩=>⟨k,(diagnostico p).mpr ⟨h,d⟩⟩⟩

theorem vistas_todas (p : Viajeros S) (u : Minima S k) : uves S=↑(vistas S k) := by
  ext z
  change _ ↔ z∈vistas S k
  rw [todas p,plena p u,diagnostico p]

theorem numero (p : Viajeros S) (u : Minima S k) :
    (uves S).ncard+#(vueltas S k)+ancho S=#S := by
  rw [vistas_todas p u,Set.ncard_coe_finset,←alcanza.mp u]
  exact CodexBSoloElCicloPuedeFingirUnaUve.contabilidad p k

theorem dos_partes (p : Viajeros S) (u : Minima S k) :
    grupos S=#(vueltas S k)+ancho S := by
  have := numero p u
  have := total p
  omega

theorem desde_cuando (p : Viajeros S) :
    Minima S k ↔ ∀ z, Todas S z → z∈candidatos S k := by
  refine ⟨fun u _=>(plena p u).mp,fun t j=>?_⟩
  have h : candidatos S j⊆candidatos S k := fun _ l=>t _ ⟨j,l⟩
  have := card_le_card h
  have := nuevas p k
  have := nuevas p j
  omega

end CodexBElMapaCompletoDeLasCandidatas
#print axioms CodexBElMapaCompletoDeLasCandidatas.monotonia
#print axioms CodexBElMapaCompletoDeLasCandidatas.mismas
#print axioms CodexBElMapaCompletoDeLasCandidatas.plena
#print axioms CodexBElMapaCompletoDeLasCandidatas.todas
#print axioms CodexBElMapaCompletoDeLasCandidatas.vistas_todas
#print axioms CodexBElMapaCompletoDeLasCandidatas.numero
#print axioms CodexBElMapaCompletoDeLasCandidatas.dos_partes
#print axioms CodexBElMapaCompletoDeLasCandidatas.desde_cuando
