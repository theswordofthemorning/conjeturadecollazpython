import CodexBDosHistoriasIgualesUnPasoDistinto

/- Codex B · R493. Dos hijos de la misma fila se encuentran en su vértice tras 19 pasos y 2 impares. Se usan nueve pares de fórmulas afines, uno por cada resto del índice módulo nueve. -/
namespace CodexBDieciochoFormulasParaElArbol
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 3900000


def par (r : ℕ) : ℕ × ℕ :=
  match r with
  | 0 => (25865,24272)
  | 1 => (84144,82524)
  | 2 => (142396,140780)
  | 3 => (200652,198428)
  | 4 => (258844,257289)
  | 5 => (317161,313116)
  | 6 => (375414,373788)
  | 7 => (433668,431900)
  | _ => (491804,490268)

def izq (n : ℕ) := (par (n%9)).1+524288*(n/9)
def der (n : ℕ) := (par (n%9)).2+524288*(n/9)

theorem tabla (r : ℕ) (h : r<9) :
    iterar 18 (pico (par r).1)=2*pico r ∧ peso 18 (pico (par r).1)=2 ∧
    iterar 18 (pico (par r).2)=12*r+5 ∧ peso 18 (pico (par r).2)=1 ∧
    r<(par r).2 ∧ (par r).2<(par r).1 := by
  interval_cases r <;> decide +kernel

theorem regla (x t : ℕ) :
    pico (x+524288*t)=pico x+2^18*(36*t) := by unfold pico;ring

theorem antes (n : ℕ) :
    iterar 18 (pico (izq n))=2*pico n ∧ peso 18 (pico (izq n))=2 ∧
    iterar 18 (pico (der n))=12*n+5 ∧ peso 18 (pico (der n))=1 ∧
    n<der n ∧ der n < izq n := by
  let r := n%9
  let t := n/9
  have m : r+9*t=n := Nat.mod_add_div _ _
  obtain ⟨a,b,c,d,e,f⟩ := tabla r (Nat.mod_lt _ (by decide))
  have u := alzar 18 (pico (par r).1) (36*t)
  have v := alzar 18 (pico (par r).2) (36*t)
  rw [a,b] at u
  rw [c,d] at v
  change iterar 18 (pico ((par r).1+524288*t))=_ ∧
    peso 18 (pico ((par r).1+524288*t))=_ ∧
    iterar 18 (pico ((par r).2+524288*t))=_ ∧
    peso 18 (pico ((par r).2+524288*t))=_ ∧ n<(par r).2+524288*t ∧
    (par r).2+524288*t<(par r).1+524288*t
  rw [regla,regla,u.1,u.2,v.1,v.2]
  unfold pico
  norm_num
  omega

theorem extremos (n : ℕ) :
    iterar 19 (pico (izq n))=pico n ∧ iterar 19 (pico (der n))=pico n ∧
    peso 19 (pico (izq n))=2 ∧ peso 19 (pico (der n))=2 := by
  obtain ⟨a,b,c,d,_⟩ := antes n
  rw [show 19=18+1 by decide,paso _ 18,paso _ 18,Cota.sumaPeso 18 1,Cota.sumaPeso 18 1,a,b,c,d,pares]
  have w (x : ℕ) : peso 1 x=x%2 := by simp [peso]
  rw [w,w]
  unfold T pico
  split_ifs <;> omega

theorem separados (n : ℕ) :
    iterar 18 (pico (izq n))≠iterar 18 (pico (der n)) := by
  obtain ⟨a,_,c,_⟩ := antes n
  rw [a,c]
  unfold pico
  omega

end CodexBDieciochoFormulasParaElArbol
#print axioms CodexBDieciochoFormulasParaElArbol.tabla
#print axioms CodexBDieciochoFormulasParaElArbol.regla
#print axioms CodexBDieciochoFormulasParaElArbol.antes
#print axioms CodexBDieciochoFormulasParaElArbol.extremos
#print axioms CodexBDieciochoFormulasParaElArbol.separados
