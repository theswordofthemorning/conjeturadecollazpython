import CodexBElAnchoQuePermanece

/- Codex B · R472. Todo viajero sin repeticiones tiene en cada capa un representante de su clase, aunque sus propias fechas sean mucho mayores. -/
namespace CodexBCadaEscapeCruzaTodasLasCapas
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M : ℕ} {C S A B Z : Finset ℕ}
set_option maxHeartbeats 2450000


def Escapa (x : ℕ) := ¬Repite x

theorem repite (x k : ℕ) : Repite (iterar k x) ↔ Repite x := by
  constructor
  · rintro ⟨i,j,l,e⟩
    exact ⟨k+i,k+j,by omega,by rw [sumar,sumar,e]⟩
  rintro ⟨i,j,l,e⟩
  exact ⟨i,j,l,by rw [←sumar,←sumar,add_comm k i,add_comm k j,sumar,sumar,e]⟩

theorem invariante (h : Identicos x y) : Escapa x ↔ Escapa y := by
  obtain ⟨i,j,e⟩ := (CodexBIdentidad.shortcut ..).mp h
  unfold Escapa
  rw [←repite x i,e,repite]

theorem distintos (p : Escapa x) : Function.Injective (fun i=>iterar i x) := by
  intro i j e
  rcases lt_trichotomy i j with l|l|l
  · exact (p ⟨i,j,l,e⟩).elim
  · exact l
  exact (p ⟨j,i,l,e.symm⟩).elim

theorem fuera (p : Escapa x) (C : Finset ℕ) : ∃ i, iterar i x∉C := by
  by_contra! h
  have t : #(range (#C+1))≤#C :=
    card_le_card_of_injOn (fun i=>iterar i x) (fun i _=>h i) (distintos p).injOn
  rw [card_range] at t
  omega

theorem cruce (p : Escapa x) (h : x∈S) (k : ℕ) :
    ∃ i, iterar i x∈salidas S k := by
  classical
  have ex := fuera p (puntos S k)
  let i := Nat.find ex
  refine ⟨i,?_⟩
  rw [capa,mem_sdiff,suma]
  refine ⟨?_,Nat.find_spec ex⟩
  have t : ∀ j < i, iterar j x∈puntos S k := fun j l=>of_not_not (Nat.find_min ex l)
  cases r : i with
  | zero => rw [iterar];exact mem_union_left _ h
  | succ j =>
    rw [paso]
    exact mem_union_right _ (mem_image_of_mem _ (t j (by omega)))

theorem atraviesa (p : Escapa x) (h : x∈S) (k : ℕ) :
    ∃ z∈salidas S k, Identicos x z := by
  obtain ⟨i,t⟩ := cruce p h k
  exact ⟨_,t,QuinceMenos.adelante i x⟩

theorem nace (q : z∈salidas S k) : ∃ x∈S, Identicos x z := by
  obtain ⟨⟨x,h,rfl⟩,_⟩ := fecha.mp q
  exact ⟨x,h,QuinceMenos.adelante k x⟩

theorem sin_vuelta (p : Minima S k) (h : x∈salidas S k) : Escapa x := by
  rintro ⟨i,j,l,e⟩
  exact l.ne (alineacion p h h e).1

theorem unicos (p : Minima S k) (u : x∈salidas S k) (v : y∈salidas S k)
    (e : Identicos x y) : x=y := by
  obtain ⟨i,j,t⟩ := (CodexBIdentidad.shortcut ..).mp e
  exact (alineacion p u v t).2

end CodexBCadaEscapeCruzaTodasLasCapas
#print axioms CodexBCadaEscapeCruzaTodasLasCapas.repite
#print axioms CodexBCadaEscapeCruzaTodasLasCapas.invariante
#print axioms CodexBCadaEscapeCruzaTodasLasCapas.distintos
#print axioms CodexBCadaEscapeCruzaTodasLasCapas.fuera
#print axioms CodexBCadaEscapeCruzaTodasLasCapas.cruce
#print axioms CodexBCadaEscapeCruzaTodasLasCapas.atraviesa
#print axioms CodexBCadaEscapeCruzaTodasLasCapas.nace
#print axioms CodexBCadaEscapeCruzaTodasLasCapas.sin_vuelta
#print axioms CodexBCadaEscapeCruzaTodasLasCapas.unicos
