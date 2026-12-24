import CodexBCadaCandidataPeriodicaEsUnaEntrada

/- Codex B · R476. En una capa de ancho mínimo, cualquier ciclo tocado por la muestra está entero en el grafo y su período cabe en el número de puntos visitados. -/
namespace CodexBElPeriodoCabeEnElGrafo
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M : ℕ} {C S A B Z : Finset ℕ}
set_option maxHeartbeats 2450000


def Gira (S : Finset ℕ) (k z : ℕ) :=
  ∃ d∈range (#(puntos S k)+1), 0<d ∧ iterar d z=z

theorem representa (h : Minima S k) (u : x∈S) (t : Repite x) :
    ∀ i, iterar i x∈puntos S k := by
  intro i
  induction i with
  | zero =>
    rw [iterar]
    by_contra v
    have e : x∈salidas S k := by
      rw [capa,suma]
      exact mem_sdiff.mpr ⟨mem_union_left _ u,v⟩
    exact sin_vuelta h e t
  | succ i ih =>
    by_contra v
    have e : iterar (i+1) x∈salidas S k := by
      rw [capa,suma,paso]
      rw [paso] at v
      exact mem_sdiff.mpr ⟨mem_union_right _ (mem_image_of_mem _ ih),v⟩
    exact sin_vuelta h e ((CodexBCadaEscapeCruzaTodasLasCapas.repite ..).mpr t)

theorem alcanza (u : z∈candidatos S k) : Alcance S z := by
  have h : z∈puntos S (k+1) := by
    rw [suma]
    rcases mem_union.mp u with l|l
    · exact mem_union_left _ (mem_inter.mp l).1
    exact mem_union_right _ (mem_filter.mp l).1
  obtain ⟨x,t,i,_,g⟩ := antes.mp h
  exact ⟨x,t,i,g⟩

theorem dentro (h : Minima S k) (u : Alcance S z) (t : Periodico z) :
    ∀ i, iterar i z∈puntos S k := by
  obtain ⟨x,p,j,rfl⟩ := u
  obtain ⟨d,l,e⟩ := t
  have v : Repite x := ⟨j,j+d,by omega,by rw [sumar,e]⟩
  intro i
  rw [←sumar]
  exact representa h p v _

theorem repiten {f : ℕ → ℕ} (w : ∀ i, f i∈C) :
    ∃ i j, i<j ∧ j≤#C ∧ f i=f j := by
  have l : #C<#(range (#C+1)) := by rw [card_range];omega
  obtain ⟨i,u,j,v,t,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to l
    (f:=f) (fun i _=>w i)
  rcases lt_or_gt_of_ne t with r|r
  · exact ⟨i,j,r,Nat.le_of_lt_succ (mem_range.mp v),e⟩
  exact ⟨j,i,r,Nat.le_of_lt_succ (mem_range.mp u),e.symm⟩

theorem prueba (h : Minima S k) (u : Alcance S z) :
    Periodico z ↔ Gira S k z := by
  refine ⟨fun t=>?_,fun ⟨d,_,l,e⟩=>⟨d,l,e⟩⟩
  obtain ⟨i,j,l,b,e⟩ := repiten (f:=fun i=>iterar i z) (dentro h u t)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l.le
  exact ⟨d,mem_range.mpr (by omega),by omega,
    invierte (k:= i) (adelante t d) t (by rw [←sumar,add_comm d i,e])⟩

theorem acotada (p : Viajeros S) (h : Minima S k) :
    Entrada S z ↔ z∈candidatos S k ∧ Gira S k z := by
  classical
  rw [←clasifica p h,vueltas,mem_filter]
  exact and_congr_right (fun t=>prueba h (alcanza t))

end CodexBElPeriodoCabeEnElGrafo
#print axioms CodexBElPeriodoCabeEnElGrafo.representa
#print axioms CodexBElPeriodoCabeEnElGrafo.alcanza
#print axioms CodexBElPeriodoCabeEnElGrafo.dentro
#print axioms CodexBElPeriodoCabeEnElGrafo.repiten
#print axioms CodexBElPeriodoCabeEnElGrafo.prueba
#print axioms CodexBElPeriodoCabeEnElGrafo.acotada
