import CodexBLosDosHijosDeCadaPuntoDelOcho

/- Codex B · R495. Árbol binario infinito de copias de una misma clase con fechas, pesos y orden estricto. Ningún par de direcciones comparte índice. -/
namespace CodexBElArbolCompletoConElMismoReloj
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2200000


def nodo (n : ℕ) : List Bool → ℕ
  | [] => n
  | c::s => hijo c (nodo n s)

theorem sube (n : ℕ) (s : List Bool) : n≤nodo n s := by
  induction s with
  | nil => exact le_rfl
  | cons c s ih => exact ih.trans (crece c _).le

theorem indice (n : ℕ) : Function.Injective (nodo n) := by
  intro s t
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => exact fun _=>rfl
    | cons d t =>
      intro e
      exact ((lt_of_le_of_lt (sube n t) (crece d _)).ne e).elim
  | cons c s ih =>
    cases t with
    | nil =>
      intro e
      exact ((lt_of_le_of_lt (sube n s) (crece c _)).ne e.symm).elim
    | cons d t =>
      intro e
      rw [nodo,nodo] at e
      obtain ⟨r,f⟩ := recupera e
      rw [ih r,f]

theorem tiempos (n : ℕ) (s : List Bool) :
    iterar (19*s.length) (pico (nodo n s))=pico n ∧
    peso (19*s.length) (pico (nodo n s))=2*s.length := by
  induction s with
  | nil => simp [nodo,iterar,peso]
  | cons c s ih =>
    rw [List.length_cons,nodo,Nat.mul_succ 19,add_comm _ 19,sumar,Cota.sumaPeso,
      (regla c _).1,(regla c _).2,ih.1,ih.2]
    omega

theorem clase (n : ℕ) (s : List Bool) : Identicos (pico (nodo n s)) (pico n) :=
  (CodexBIdentidad.shortcut ..).mpr ⟨_,0,(tiempos n s).1.trans (by rw [iterar])⟩

theorem todas (p : viajero a) (g : Acierta a b h n) (s : List Bool) :
    Acierta a b h (nodo n s) := by
  induction s with
  | nil => exact g
  | cons c s ih => exact pasa p ih c

theorem anida (n : ℕ) (s t : List Bool) : nodo n (s++t)=nodo (nodo n t) s := by
  induction s with
  | nil => rfl
  | cons c s ih => rw [List.cons_append,nodo,nodo,ih]

theorem sufijo (n : ℕ) (s t : List Bool) :
    iterar (19*s.length) (pico (nodo n (s++t)))=pico (nodo n t) := by
  rw [anida,(tiempos ..).1]

theorem paso_comun (n : ℕ) (s t : List Bool) :
    Comun (pico (nodo n (s++t))) (pico (nodo n t)) (19*s.length) 0 ↔
    SinVuelta (pico (nodo n (s++t))) (19*s.length) :=
  ⟨CodexBLaRelacionDePrimerEncuentro.previa,
    fun v=>CodexBLaPrimeraUveAntesDeLaFecha.origen v (sufijo ..)⟩

end CodexBElArbolCompletoConElMismoReloj
#print axioms CodexBElArbolCompletoConElMismoReloj.sube
#print axioms CodexBElArbolCompletoConElMismoReloj.indice
#print axioms CodexBElArbolCompletoConElMismoReloj.tiempos
#print axioms CodexBElArbolCompletoConElMismoReloj.clase
#print axioms CodexBElArbolCompletoConElMismoReloj.todas
#print axioms CodexBElArbolCompletoConElMismoReloj.anida
#print axioms CodexBElArbolCompletoConElMismoReloj.sufijo
#print axioms CodexBElArbolCompletoConElMismoReloj.paso_comun
