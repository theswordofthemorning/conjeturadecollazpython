import CodexBElArbolCompletoConElMismoReloj

/- Codex B · R496. Las ramas divergentes del árbol se reúnen por primera vez exactamente en su ancestro común cuando la raíz es ajena a todo ciclo. Cada clase tiene un árbol de éstos. -/
namespace CodexBLaUveSeLeeEnLaDireccion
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2200000


theorem formula (n : ℕ) (s t u : List Bool) :
    Comun (pico (nodo n (s++true::u))) (pico (nodo n (t++false::u)))
      (19*s.length+19) (19*t.length+19) ↔ ¬Periodico (pico (nodo n u)) := by
  have x : iterar (19*s.length) (pico (nodo n (s++true::u)))=pico (izq (nodo n u)) :=
    sufijo n s (true::u)
  have y : iterar (19*t.length) (pico (nodo n (t++false::u)))=pico (der (nodo n u)) :=
    sufijo n t (false::u)
  apply bifurcacion (i:=19*s.length+18) (j:=19*t.length+18)
  · rw [add_assoc,sumar (19*s.length),x];exact (extremos _).1
  · rw [add_assoc,sumar (19*t.length),y];exact (extremos _).2.1
  rw [sumar (19*s.length),sumar (19*t.length),x,y]
  exact separados _

def Arbol (n : ℕ) :=
  Function.Injective (nodo n) ∧
  (∀ s : List Bool, iterar (19*s.length) (pico (nodo n s))=pico n ∧
    peso (19*s.length) (pico (nodo n s))=2*s.length) ∧
  (∀ s t u : List Bool, Comun (pico (nodo n (s++true::u))) (pico (nodo n (t++false::u)))
      (19*s.length+19) (19*t.length+19)) ∧
  (∀ s t : List Bool, Comun (pico (nodo n (s++t))) (pico (nodo n t)) (19*s.length) 0)

theorem arbol (v : ¬Periodico (pico n)) : Arbol n := by
  have q (u : List Bool) : ¬Periodico (pico (nodo n u)) := by
    intro t
    have h := adelante t (19*u.length)
    rw [(tiempos ..).1] at h
    exact v h
  refine ⟨indice _,tiempos _,fun s t u=>(formula ..).mpr (q u),fun s t=>?_⟩
  exact CodexBLaPrimeraUveAntesDeLaFecha.origen
    (libre (by rw [sufijo];exact q t)) (sufijo ..)

theorem solo (p : Arbol n) : ¬Periodico (pico n) :=
  (formula n [] [] []).mp (p.2.2.1 [] [] [])

theorem mismo_dibujo (p : viajero a) (b h : ℕ) (l : 0<x) :
    ∃ n, Identicos x (pico n) ∧ Arbol n ∧ ∀ s, Acierta a b h (nodo n s) := by
  obtain ⟨n,u,q⟩ := cubre p b h l
  exact ⟨n,q,arbol ((exacto p).mp u),CodexBElArbolCompletoConElMismoReloj.todas p u⟩

end CodexBLaUveSeLeeEnLaDireccion
#print axioms CodexBLaUveSeLeeEnLaDireccion.formula
#print axioms CodexBLaUveSeLeeEnLaDireccion.arbol
#print axioms CodexBLaUveSeLeeEnLaDireccion.solo
#print axioms CodexBLaUveSeLeeEnLaDireccion.mismo_dibujo
