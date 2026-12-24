import CodexBDiecinueveEsElPrimerRelojComun

/- Codex B · R500. Dos preimágenes en la fila 18n+8 por cada unidad ternaria, a tiempo 19 y peso dos. La tabla se comprueba por reducción y se prolonga por congruencias. -/
namespace CodexBDosOrigenesParaCadaUnidad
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
set_option maxHeartbeats 13000000


def dupla (r : ℕ) : ℕ × ℕ :=
  match r with
  | 1 => (1820,3228)
  | 2 => (4854,6472)
  | 4 => (12060,12944)
  | 5 => (15772,16080)
  | 7 => (22300,22652)
  | 8 => (24272,25865)
  | 10 => (31516,32348)
  | 11 => (33980,35593)
  | 13 => (41244,42012)
  | 14 => (44828,45302)
  | 16 => (51780,51781)
  | 17 => (50972,55017)
  | 19 => (60681,61490)
  | 20 => (63108,64726)
  | 22 => (70390,71148)
  | 23 => (74012,74428)
  | 25 => (80668,80905)
  | 26 => (82524,84144)
  | 28 => (89808,90617)
  | 29 => (91932,93828)
  | 31 => (99516,100326)
  | 32 => (103158,103561)
  | 34 => (109833,110032)
  | 35 => (111644,113270)
  | 37 => (119542,119744)
  | 38 => (122576,122980)
  | 40 => (128644,129452)
  | 41 => (132284,132688)
  | 43 => (138960,139036)
  | 44 => (140780,142396)
  | 46 => (148060,148868)
  | 47 => (149276,152092)
  | 49 => (157468,158580)
  | 50 => (161412,161564)
  | 52 => (168220,168284)
  | 53 => (169756,171524)
  | 55 => (177180,177796)
  | 56 => (179612,181228)
  | 58 => (187657,187676)
  | 59 => (190236,190940)
  | 61 => (197212,197366)
  | 62 => (198428,200652)
  | 64 => (206316,207113)
  | 65 => (208668,210332)
  | 67 => (214812,216822)
  | 68 => (219932,220071)
  | 70 => (226332,226540)
  | 71 => (228124,229660)
  | 73 => (235292,236240)
  | 74 => (237852,239489)
  | 76 => (245148,245961)
  | 77 => (249097,249198)
  | 79 => (255468,255670)
  | 80 => (257289,258844)
  | _ => (0,0)

def enlace (n z : ℕ) : Prop :=
  iterar 19 (pico n)=z ∧ peso 19 (pico n)=2 ∧ 9*pico n<2^19*z

theorem inicial (r : ℕ) (l : r<81) (u : r%3≠0) :
    (dupla r).1<(dupla r).2 ∧ enlace (dupla r).1 r ∧ enlace (dupla r).2 r := by
  unfold enlace
  revert u
  interval_cases r <;> decide +kernel

theorem eleva (e : enlace n r) (t : ℕ) :
    enlace (n+262144*t) (r+81*t) := by
  have v : pico (n+262144*t)=pico n+2^19*(9*t) := by unfold pico;ring
  obtain ⟨a,b,c⟩ := e
  have g := alzar 19 (pico n) (9*t)
  rw [a,b] at g
  unfold enlace
  rw [v,g.1,g.2]
  norm_num at c ⊢
  omega

def menor (z : ℕ) := (dupla (z%81)).1+262144*(z/81)
def mayor (z : ℕ) := (dupla (z%81)).2+262144*(z/81)

theorem doble (u : z%3≠0) : menor z<mayor z ∧ enlace (menor z) z ∧ enlace (mayor z) z := by
  obtain ⟨l,a,b⟩ := inicial (z%81) (by omega) (by omega)
  have m := eleva a (z/81)
  have n := eleva b (z/81)
  rw [Nat.mod_add_div] at m n
  exact ⟨Nat.add_lt_add_right l _,m,n⟩

end CodexBDosOrigenesParaCadaUnidad
#print axioms CodexBDosOrigenesParaCadaUnidad.inicial
#print axioms CodexBDosOrigenesParaCadaUnidad.eleva
#print axioms CodexBDosOrigenesParaCadaUnidad.doble
