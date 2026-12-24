import CodexBElLectorInversoDeLaFila

/- Codex B · R499. Se requieren al menos 19 pasos si el plazo y el peso de ambos hijos son los mismos en toda la fila. -/
namespace CodexBDiecinueveEsElPrimerRelojComun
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
open CodexBElLectorInversoDeLaFila (opciones comunes Par test)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 12500000


def pruebas (k : ℕ) : ℕ × ℕ :=
  match k with
  | 10 => (1,1)
  | 11 => (3,3)
  | 12 => (1,1)
  | 13 => (1,1)
  | 14 => (52,52)
  | 15 => (59,59)
  | 16 => (1,5)
  | 17 => (69,74)
  | _ => (0,0)

def distintos (k : ℕ) :=
  (comunes k (pruebas k).1).all (fun p=> !(comunes k (pruebas k).2).contains p)

theorem tabla (k : ℕ) (l : k<18) : distintos k=true := by
  interval_cases k <;> decide +kernel

theorem minimo (p : ∀ n, Par k P n) : 19≤k+1 := by
  by_contra! l
  have t := tabla k (by omega)
  have a := (test ..).mpr (p (pruebas k).1)
  have b := (test ..).mpr (p (pruebas k).2)
  have e := List.all_eq_true.mp t P a
  have f := List.contains_iff_mem.mpr b
  simp only [f,Bool.not_true,Bool.false_eq_true] at e

theorem fijo (n : ℕ) : Par 18 2 n := by
  obtain ⟨x,_,y,_⟩ := CodexBDieciochoFormulasParaElArbol.antes n
  exact ⟨izq n,der n,x,y,(extremos n).2.2⟩

theorem optimo : IsLeast {d : ℕ | ∃ k P, d=k+1 ∧ ∀ n, Par k P n} 19 := by
  refine ⟨⟨18,2,rfl,fijo⟩,?_⟩
  rintro d ⟨k,p,rfl,h⟩
  exact minimo h

end CodexBDiecinueveEsElPrimerRelojComun
#print axioms CodexBDiecinueveEsElPrimerRelojComun.tabla
#print axioms CodexBDiecinueveEsElPrimerRelojComun.minimo
#print axioms CodexBDiecinueveEsElPrimerRelojComun.fijo
#print axioms CodexBDiecinueveEsElPrimerRelojComun.optimo
