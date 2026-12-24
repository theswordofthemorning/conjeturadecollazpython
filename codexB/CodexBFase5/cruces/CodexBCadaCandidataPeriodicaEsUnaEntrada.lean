import CodexBElMapaCompletoDeLasCandidatas

/- Codex B · R475. Los falsos vértices del mapa completo son exactamente los puntos en los que alguna rama entra por primera vez en un ciclo. -/
namespace CodexBCadaCandidataPeriodicaEsUnaEntrada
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M : ℕ} {C S A B Z : Finset ℕ}
set_option maxHeartbeats 2450000


def Entrada (S : Finset ℕ) (z : ℕ) :=
  Periodico z ∧ ∃ x∈S, ∃ i, iterar i x=z ∧ SinVuelta x i

theorem presente (e : Alcance S x) : ∃ k, x∈puntos S k := by
  obtain ⟨y,t,i,u⟩ := e
  exact ⟨i+1,antes.mpr ⟨y,t,i,Nat.lt_succ_self _,u⟩⟩

theorem propaga (e : Alcance S x) (i : ℕ) : Alcance S (iterar i x) := by
  obtain ⟨y,t,j,rfl⟩ := e
  exact ⟨y,t,j+i,sumar ..⟩

theorem previo_en (p : Alcance S z) (g : Periodico z) :
    ∃ x, Alcance S x ∧ T x=z ∧ Periodico x := by
  obtain ⟨i,t,h⟩ := g
  cases i with
  | zero => omega
  | succ i => exact ⟨_,propaga p i,(paso z i).symm.trans h,adelante ⟨_,t,h⟩ i⟩

theorem ve (e : Entrada S z) : Todas S z := by
  obtain ⟨p,x,l,i,rfl,h⟩ := e
  obtain ⟨v,q,t,w⟩ := previo_en (show Alcance S _ from ⟨x,l,i,rfl⟩) p
  obtain ⟨j,u⟩ := presente q
  cases i with
  | zero =>
    rw [iterar] at t ⊢
    exact ⟨j,mem_union_left _ (mem_inter.mpr ⟨l,mem_image.mpr ⟨v,u,t⟩⟩)⟩
  | succ i =>
    have d : iterar i x≠v := fun r=>ajeno h (Nat.lt_succ_self i) (r.symm ▸ w)
    have a : iterar i x∈puntos S (i+1) := antes.mpr ⟨x,l,i,Nat.lt_succ_self _,rfl⟩
    exact ⟨max (i+1) j,mem_union_right _ (es_bifurca.mpr
      ⟨_,inclusion S (le_max_left ..) a,v,inclusion S (le_max_right ..) u,
        d,(paso x i).symm,t⟩)⟩

theorem llega (p : Periodico z) (a : Alcance S x) (t : T x=z) (u : ¬Periodico x) :
    Entrada S z := by
  obtain ⟨y,r,i,rfl⟩ := a
  refine ⟨p,y,r,i+1,by rw [paso,t],?_⟩
  intro j h k l e
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with b|rfl
  · exact libre u j b k l e
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l.le
  exact u ⟨d,by omega,by rw [←sumar,e]⟩

theorem entra (e : Todas S z) (p : Periodico z) : Entrada S z := by
  obtain ⟨k,t⟩ := e
  rcases mem_union.mp t with h|h
  · exact ⟨p,z,(mem_inter.mp h).1,0,by rw [iterar],fun _ l=>by omega⟩
  obtain ⟨x,u,y,v,d,f,g⟩ := es_bifurca.mp h
  have b (w : ℕ) (l : w∈puntos S k) : Alcance S w := by
    obtain ⟨r,e,i,_,s⟩ := antes.mp l
    exact ⟨r,e,i,s⟩
  by_cases q : Periodico x
  · exact llega p (b y v) g (fun r=>d (invierte (k:=1) q r (by
      simpa only [iterar] using f.trans g.symm)))
  exact llega p (b x u) f q

theorem clasifica (p : Viajeros S) (g : Minima S k) :
    z∈vueltas S k ↔ Entrada S z := by
  classical
  rw [vueltas,mem_filter,←plena p g]
  exact ⟨fun ⟨e,t⟩=>entra e t,fun h=>⟨ve h,h.1⟩⟩

end CodexBCadaCandidataPeriodicaEsUnaEntrada
#print axioms CodexBCadaCandidataPeriodicaEsUnaEntrada.presente
#print axioms CodexBCadaCandidataPeriodicaEsUnaEntrada.propaga
#print axioms CodexBCadaCandidataPeriodicaEsUnaEntrada.previo_en
#print axioms CodexBCadaCandidataPeriodicaEsUnaEntrada.ve
#print axioms CodexBCadaCandidataPeriodicaEsUnaEntrada.llega
#print axioms CodexBCadaCandidataPeriodicaEsUnaEntrada.entra
#print axioms CodexBCadaCandidataPeriodicaEsUnaEntrada.clasifica
