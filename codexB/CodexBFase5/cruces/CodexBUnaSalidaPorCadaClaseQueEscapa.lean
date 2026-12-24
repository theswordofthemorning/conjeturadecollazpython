import CodexBCadaEscapeCruzaTodasLasCapas

/- Codex B · R473. La pendiente final del número de vértices visitados cuenta exactamente las clases divergentes de toda muestra finita. -/
namespace CodexBUnaSalidaPorCadaClaseQueEscapa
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M : ℕ} {C S A B Z : Finset ℕ}
set_option maxHeartbeats 2450000


def Ajenas (C : Finset ℕ) := ∀ x∈C, ∀ y∈C, Identicos x y → x=y
def Incluye (S C : Finset ℕ) := ∀ x∈C, ∃ y∈S, Identicos x y
def Divergen (C : Finset ℕ) := ∀ x∈C, Escapa x
def Exacta (C S : Finset ℕ) := Ajenas C ∧ Divergen C ∧ Incluye S C ∧
  ∀ x∈S, Escapa x → ∃ y∈C, Identicos x y

theorem cuenta (p : Ajenas C) (q : Incluye B C) : #C≤#B := by
  classical
  have f : ∀ x, ∃ y, x∈C → y∈B ∧ Identicos x y := by
    intro x
    by_cases u : x∈C
    · obtain ⟨y,r,t⟩ := q x u
      exact ⟨y,fun _=>⟨r,t⟩⟩
    exact ⟨0,fun h=>(u h).elim⟩
  choose w h using f
  apply card_le_card_of_injOn w (fun x u=>(h x u).1)
  intro x a y b e
  have r := (h x a).2
  rw [e] at r
  exact p x a y b (identicos_trans r (identicos_symm (h y b).2))

theorem cualquier_capa (p : Ajenas C) (d : Divergen C) (v : Incluye S C) (k : ℕ) :
    #C≤#(salidas S k) := by
  apply cuenta p
  intro x l
  obtain ⟨y,t,e⟩ := v x l
  obtain ⟨z,u,g⟩ := atraviesa ((invariante e).mp (d x l)) t k
  exact ⟨z,u,identicos_trans e g⟩

theorem vienen (S : Finset ℕ) (k : ℕ) : Incluye S (salidas S k) := by
  intro x l
  obtain ⟨y,t,e⟩ := nace l
  exact ⟨y,t,identicos_symm e⟩

theorem criterio : Minima S k ↔ Ajenas (salidas S k) ∧ Divergen (salidas S k) :=
  ⟨fun p=>⟨fun _ h _ t=>unicos p h t,fun _ l=>sin_vuelta p l⟩,
    fun ⟨h,t⟩=>cualquier_capa h t (vienen S k)⟩

theorem exacta (p : Minima S k) : Exacta (salidas S k) S :=
  ⟨(criterio.mp p).1,(criterio.mp p).2,vienen S k,fun _ l d=>atraviesa d l k⟩

theorem protege (p : Incluye B S) (q : Incluye S C) : Incluye B C := by
  intro x l
  obtain ⟨y,u,v⟩ := q x l
  obtain ⟨z,r,t⟩ := p y u
  exact ⟨z,r,identicos_trans v t⟩

theorem monotona (p : Incluye B S) : ancho S≤ancho B :=
  cualquier_capa (exacta (minimo S)).1 (exacta (minimo S)).2.1
    (protege p (vienen S _)) (nivel B)

theorem resultado (p : Exacta C S) : #C=ancho S := by
  refine le_antisymm (cualquier_capa p.1 p.2.1 p.2.2.1 (nivel S)) ?_
  apply cuenta (exacta (minimo S)).1
  intro x h
  obtain ⟨y,t,e⟩ := vienen S (nivel S) x h
  obtain ⟨z,u,v⟩ := p.2.2.2 y t ((invariante e).mp (sin_vuelta (minimo S) h))
  exact ⟨z,u,identicos_trans e v⟩

theorem positivo : 0<ancho S ↔ ∃ x∈S, Escapa x := by
  constructor
  · intro p
    obtain ⟨z,h⟩ := card_pos.mp p
    obtain ⟨x,t,e⟩ := nace h
    exact ⟨x,t,(invariante e).mpr (sin_vuelta (minimo S) h)⟩
  rintro ⟨x,t,p⟩
  obtain ⟨z,h,_⟩ := atraviesa p t (nivel S)
  exact card_pos.mpr ⟨z,h⟩

theorem nulo : ancho S=0 ↔ ∀ x∈S, Repite x := by
  rw [show ancho S=0 ↔ ¬0<ancho S by omega,positivo]
  simp only [Escapa,not_exists,not_and,not_not]

theorem finito : (∃ k, salidas S k=∅) ↔ ∀ x∈S, Repite x := by
  rw [←nulo]
  constructor
  · rintro ⟨k,q⟩
    have v := menor S k
    rw [q,card_empty] at v
    omega
  exact fun p=>⟨nivel S,card_eq_zero.mp p⟩

end CodexBUnaSalidaPorCadaClaseQueEscapa
#print axioms CodexBUnaSalidaPorCadaClaseQueEscapa.cuenta
#print axioms CodexBUnaSalidaPorCadaClaseQueEscapa.cualquier_capa
#print axioms CodexBUnaSalidaPorCadaClaseQueEscapa.vienen
#print axioms CodexBUnaSalidaPorCadaClaseQueEscapa.criterio
#print axioms CodexBUnaSalidaPorCadaClaseQueEscapa.exacta
#print axioms CodexBUnaSalidaPorCadaClaseQueEscapa.protege
#print axioms CodexBUnaSalidaPorCadaClaseQueEscapa.monotona
#print axioms CodexBUnaSalidaPorCadaClaseQueEscapa.resultado
#print axioms CodexBUnaSalidaPorCadaClaseQueEscapa.positivo
#print axioms CodexBUnaSalidaPorCadaClaseQueEscapa.nulo
#print axioms CodexBUnaSalidaPorCadaClaseQueEscapa.finito
