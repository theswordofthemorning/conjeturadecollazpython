import CodexBLasSalidasSonLaCapaNueva

/- Codex B · R470. Cerrar el grafo requiere y basta poder entregar cada llegada en k a una visita anterior de alguien de la misma muestra. -/
namespace CodexBElUltimoRelevoDeLaMuestra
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M : ℕ} {C S A B Z : Finset ℕ}
set_option maxHeartbeats 2450000


theorem cerrado : salidas S k=∅ ↔ puntos S (k+1)⊆puntos S k := by
  rw [capa,sdiff_eq_empty_iff_subset]

theorem completo : salidas S k=∅ ↔ ∀ z, Alcance S z → z∈puntos S k := by
  constructor
  · intro h z p
    obtain ⟨x,l,i,rfl⟩ := p
    have t := cerrado.mp h
    rw [suma] at t
    induction i with
    | zero => rw [iterar];exact t (mem_union_left _ l)
    | succ i ih =>
      rw [paso]
      exact t (mem_union_right _ (mem_image_of_mem _ ih))
  intro f
  apply cerrado.mpr
  intro z t
  obtain ⟨x,p,i,_,e⟩ := antes.mp t
  exact f z ⟨x,p,i,e⟩

theorem sigue (h : salidas S k=∅) (l : k≤j) : salidas S j=∅ :=
  completo.mpr (fun z t=>inclusion S l (completo.mp h z t))

theorem candidatos_todos (p : Viajeros S) : #(candidatos S k)=#S ↔ salidas S k=∅ := by
  have := nuevas p k
  rw [←card_eq_zero]
  omega

theorem agujero (h : salidas S k≠∅) :
    ∃ x∈S, ∀ y∈S, ∀ j<k, iterar j y≠iterar k x := by
  obtain ⟨z,p⟩ := nonempty_iff_ne_empty.mpr h
  obtain ⟨⟨x,u,rfl⟩,v⟩ := fecha.mp p
  exact ⟨x,u,v⟩

theorem relevo : salidas S k=∅ ↔ ∀ x∈S, ∃ y∈S, ∃ j<k, iterar j y = iterar k x := by
  refine ⟨fun h x p=>antes.mp (completo.mp h _ ⟨x,p,k,rfl⟩),fun f=>?_⟩
  by_contra h
  obtain ⟨x,p,v⟩ := agujero h
  obtain ⟨y,u,j,l,e⟩ := f x p
  exact v y u j l e

theorem ultimo (h : salidas S (k+1)=∅) (g : salidas S k≠∅) :
    ∃ x∈S, (∀ y∈S, ∀ j<k, iterar j y≠iterar k x) ∧
      ∃ y∈S, ∃ j≤k, iterar j y = iterar (k+1) x := by
  obtain ⟨x,l,f⟩ := agujero g
  obtain ⟨y,t,j,r,e⟩ := relevo.mp h x l
  exact ⟨x,l,f,y,t,j,Nat.le_of_lt_succ r,e⟩

end CodexBElUltimoRelevoDeLaMuestra
#print axioms CodexBElUltimoRelevoDeLaMuestra.cerrado
#print axioms CodexBElUltimoRelevoDeLaMuestra.completo
#print axioms CodexBElUltimoRelevoDeLaMuestra.sigue
#print axioms CodexBElUltimoRelevoDeLaMuestra.candidatos_todos
#print axioms CodexBElUltimoRelevoDeLaMuestra.agujero
#print axioms CodexBElUltimoRelevoDeLaMuestra.relevo
#print axioms CodexBElUltimoRelevoDeLaMuestra.ultimo
