import CodexBLaUveSeLeeEnLaDireccion

/- Codex B · R497. En el piso k hay exactamente 2^k sitios de la misma clase. A lo sumo uno podría no ser una primera V. -/
namespace CodexBDosALaAltura
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBLaPrimeraUveEntreTodosLosDesfases (Comun)
open CodexBLasUvesAntesDeTodaVuelta (SinVuelta)
open CodexBUnaUveMenosQueSemillas (Viajeros uves simetria)
open CodexBElPrecioDeUnCicloDesconocido (Periodico invierte)
open CodexBNingunaPrimeraUveEsPeriodica (adelante previo libre ninguno)
open CodexBSoloElCicloPuedeFingirUnaUve (candidatos salidas vueltas diagnostico)
open CodexBLasUvesQueYaExistenEnLaVentana (vistas tiempo)
open CodexBLasSalidasSonLaCapaNueva (puntos Alcance antes inclusion suma capa fecha)
open CodexBCopiaSimultanea (D Q A alza cabecera)
open CodexBCincoFechasDeAjuste (prolonga)
open CodexBElMaximoEnUnaSolaProgresion (serie fila)
open CodexBVentanaTernaria (largo)
open CodexBUnImparEnFechaFija (Ajuste recorre)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm LlegaA1 llega_a_1_iff Collatz)
open CodexBAUnaHoraTodosLosDestinos (Banda espera hora prepara todos siguiente unidad viaja rango)
open CodexBContarAristasEnLugarDeParejas (es_bifurca)
open CodexBDeCadaAristaASuOrigen (pasos sale)
open CodexBLosTresLugaresDeUnaCandidata (DosRamas Sitio Dentro impar pares terna fuerza viajan)
open CodexBElMapaUniversalDeUnaSubfamilia (Pareja Visible dentro sincrona realiza)
open CodexBTodasLasPrimerasUvesDeUnaSubfamilia (Uve Leida lee sincrona_primera)
open CodexBTodoCicloDejaUnOcho (Pico SinOtros Acotados mayor)
open CodexBNingunaProgresionCabeEnLosCiclos (nunca)
open CodexBLaFilaDeLosDieciocho (pico Acierta Desde Repite Arrastra Densa exacto repite arrastra propaga)
open CodexBCopiasEnProgresion (quita)
open CodexBTodaClaseTieneUnaUveDelOcho (dobla ajeno ajusta cubre ocho inicio)
open CodexBRepresentantesFinitos (Finitas)
open CodexBLaPrimeraUveDeCadaClase (Nueva Elegida SinNueva unica elige igual cero destino)
open CodexBHastaDondeHabriaQueLeerLaFila (Basta finitas cierra)
open CodexBLaEscasezDeClasesNuevas (Separa EnTramo Fallan nuevas ciclicas)
open CodexBHayTramosLimpiosDeCualquierLargo (Tramo adopta lista densa)
open CodexBLaInduccionQueFaltaEnLaFila (Induccion Prolonga sigue criterio)
open CodexBLaPrimeraUveAntesDeLaFecha (doble)
open CodexBDieciochoFormulasParaElArbol (izq der extremos separados)
open CodexBLosDosHijosDeCadaPuntoDelOcho (hijo orden crece regla recupera misma bifurcacion pasa uno)
open CodexBElArbolCompletoConElMismoReloj (nodo indice tiempos clase anida sufijo)
open CodexBLaUveSeLeeEnLaDireccion (Arbol arbol mismo_dibujo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2200000


def nivel (n : ℕ) : ℕ → Finset ℕ
  | 0 => {n}
  | k+1 => ((nivel n k).image (hijo true))∪((nivel n k).image (hijo false))

theorem ramas (C : Finset ℕ) : Disjoint (C.image (hijo true)) (C.image (hijo false)) := by
  rw [disjoint_left]
  intro x a b
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  obtain ⟨j,_,e⟩ := mem_image.mp b
  exact Bool.false_ne_true (recupera e).2

theorem tamano (n k : ℕ) : #(nivel n k)=2^k := by
  have w (c : Bool) : Function.Injective (hijo c) := fun _ _ e=>(recupera e).1
  induction k with
  | zero => simp [nivel]
  | succ k ih =>
    rw [nivel,card_union_of_disjoint (ramas _),card_image_of_injective _ (w true),
      card_image_of_injective _ (w false),ih,pow_succ]
    omega

theorem palabra (p : i∈nivel n k) : ∃ s : List Bool, s.length=k ∧ nodo n s = i := by
  induction k generalizing i with
  | zero =>
    rw [nivel,mem_singleton] at p
    exact ⟨[],rfl,p.symm⟩
  | succ k ih =>
    rw [nivel,mem_union] at p
    rcases p with u|u
    · obtain ⟨j,l,rfl⟩ := mem_image.mp u
      obtain ⟨s,t,rfl⟩ := ih l
      exact ⟨true::s,by simp [t],rfl⟩
    obtain ⟨j,l,rfl⟩ := mem_image.mp u
    obtain ⟨s,t,rfl⟩ := ih l
    exact ⟨false::s,by simp [t],rfl⟩

theorem reloj (p : i∈nivel n k) : iterar (19*k) (pico i)=pico n ∧ peso (19*k) (pico i)=2*k := by
  obtain ⟨s,rfl,rfl⟩ := palabra p
  exact tiempos n s

theorem maximo (p : viajero a) (g : Acierta a b h n) (t : i∈nivel n k) :
    Acierta a b h i := by
  obtain ⟨s,_,rfl⟩ := palabra t
  exact CodexBElArbolCompletoConElMismoReloj.todas p g s

open scoped Classical

theorem falta (p : viajero a) (b h n k : ℕ) :
    #((nivel n k).filter fun i=>¬Acierta a b h i)≤1 := by
  apply card_le_one.mpr
  intro x u y v
  obtain ⟨l,t⟩ := mem_filter.mp u
  obtain ⟨r,g⟩ := mem_filter.mp v
  rw [exacto p,not_not] at t g
  exact CodexBLaEscasezDeClasesNuevas.fila_iny
    (invierte t g ((reloj l).1.trans (reloj r).1.symm))

theorem muchas (p : viajero a) (b h n k : ℕ) :
    2^k≤#((nivel n k).filter (Acierta a b h))+1 := by
  have t := card_filter_add_card_filter_not (s:=nivel n k) (Acierta a b h)
  rw [tamano] at t
  have := falta p b h n k
  omega

end CodexBDosALaAltura
#print axioms CodexBDosALaAltura.ramas
#print axioms CodexBDosALaAltura.tamano
#print axioms CodexBDosALaAltura.palabra
#print axioms CodexBDosALaAltura.reloj
#print axioms CodexBDosALaAltura.maximo
#print axioms CodexBDosALaAltura.falta
#print axioms CodexBDosALaAltura.muchas
