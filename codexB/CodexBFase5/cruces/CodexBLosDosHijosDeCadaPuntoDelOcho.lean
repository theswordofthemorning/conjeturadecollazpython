import CodexBDieciochoFormulasParaElArbol

/- Codex B · R494. La igualdad de la primera V se realiza en la propia fila a fechas 19 y 19. Sólo puede fallar en un punto periódico y al menos uno de los dos hijos es siempre una V verdadera. -/
namespace CodexBLosDosHijosDeCadaPuntoDelOcho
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2200000


def hijo (c : Bool) (n : ℕ) := if c then izq n else der n

theorem orden (n : ℕ) : n<der n ∧ der n < izq n :=
  (CodexBDieciochoFormulasParaElArbol.antes n).2.2.2.2

theorem crece (c : Bool) (n : ℕ) : n<hijo c n := by
  have := orden n
  unfold hijo
  split <;> omega

theorem regla (c : Bool) (n : ℕ) :
    iterar 19 (pico (hijo c n))=pico n ∧ peso 19 (pico (hijo c n))=2 := by
  obtain ⟨p,q,r,s⟩ := extremos n
  unfold hijo
  split
  · exact ⟨p,r⟩
  exact ⟨q,s⟩

theorem recupera {c e : Bool} (t : hijo c n=hijo e m) : n=m ∧ c=e := by
  have h := (regla c n).1
  rw [t,(regla ..).1] at h
  have f := CodexBLaEscasezDeClasesNuevas.fila_iny h
  subst m
  have u := orden n
  cases c <;> cases e <;> simp [hijo] at * <;> omega

theorem misma (c : Bool) (n : ℕ) : Identicos (pico (hijo c n)) (pico n) :=
  (CodexBIdentidad.shortcut ..).mpr ⟨19,0,by rw [(regla ..).1,iterar]⟩

theorem bifurcacion (e : iterar (i+1) x=z) (g : iterar (j+1) y=z)
    (t : iterar i x≠iterar j y) :
    Comun x y (i+1) (j+1) ↔ ¬Periodico z := by
  refine ⟨fun u p=>?_,fun l=>doble (libre (by rwa [e])) (libre (by rwa [g])) (e.trans g.symm) t⟩
  obtain ⟨v,a,b⟩ := previo p
  rw [paso] at e g
  rcases CodexBTriangulacionPorCapas.bifurca (a.trans e.symm) (a.trans g.symm) with r|r|r
  · exact CodexBNingunaPrimeraUveEsPeriodica.ajeno (CodexBLaRelacionDePrimerEncuentro.previa u)
      (Nat.lt_succ_self _) (r ▸ b)
  · exact CodexBNingunaPrimeraUveEsPeriodica.ajeno
      (CodexBLaRelacionDePrimerEncuentro.previa (simetria u)) (Nat.lt_succ_self _) (r ▸ b)
  exact t r

theorem primera (n : ℕ) :
    Comun (pico (izq n)) (pico (der n)) 19 19 ↔ ¬Periodico (pico n) :=
  bifurcacion (i:=18) (j:=18) (extremos n).1 (extremos n).2.1 (separados n)

theorem fila (p : viajero a) (b h n : ℕ) :
    Acierta a b h n ↔ Comun (pico (izq n)) (pico (der n)) 19 19 :=
  (exacto p).trans (primera n).symm

theorem pasa (p : viajero a) (g : Acierta a b h n) (c : Bool) :
    Acierta a b h (hijo c n) := by
  apply (exacto p).mpr
  intro t
  have e := adelante t 19
  rw [(regla ..).1] at e
  exact (exacto p).mp g e

theorem uno (p : viajero a) (b h n : ℕ) : Acierta a b h (izq n) ∨ Acierta a b h (der n) := by
  rw [exacto p,exacto p]
  by_contra! v
  have r := invierte (k:=19) v.1 v.2 ((extremos n).1.trans (extremos n).2.1.symm)
  exact (orden n).2.ne (CodexBLaEscasezDeClasesNuevas.fila_iny r.symm)

end CodexBLosDosHijosDeCadaPuntoDelOcho
#print axioms CodexBLosDosHijosDeCadaPuntoDelOcho.orden
#print axioms CodexBLosDosHijosDeCadaPuntoDelOcho.crece
#print axioms CodexBLosDosHijosDeCadaPuntoDelOcho.regla
#print axioms CodexBLosDosHijosDeCadaPuntoDelOcho.recupera
#print axioms CodexBLosDosHijosDeCadaPuntoDelOcho.misma
#print axioms CodexBLosDosHijosDeCadaPuntoDelOcho.bifurcacion
#print axioms CodexBLosDosHijosDeCadaPuntoDelOcho.primera
#print axioms CodexBLosDosHijosDeCadaPuntoDelOcho.fila
#print axioms CodexBLosDosHijosDeCadaPuntoDelOcho.pasa
#print axioms CodexBLosDosHijosDeCadaPuntoDelOcho.uno
