import CodexBLaFilaDeLosDieciocho

/- Codex B · R486. Toda clase positiva tiene un representante 18n+8 que es una primera V genuina en cualquier subfamilia, incluso si su destino fuera otro ciclo o una fuga. -/
namespace CodexBTodaClaseTieneUnaUveDelOcho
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2200000


theorem dobla (x d : ℕ) : Identicos x (2^d*x) :=
  (CodexBIdentidad.shortcut ..).mpr ⟨0,d,by rw [iterar,quita]⟩

theorem ajeno (p : ¬Periodico x) (d : ℕ) : ¬Periodico (2^d*x) := by
  intro t
  have v := adelante t d
  rw [quita] at v
  exact p v

theorem fuera (l : 0<x) (u : x%3≠0) :
    ∃ y, Identicos x y ∧ y%3≠0 ∧ ¬Periodico y := by
  by_cases f : Periodico x
  · obtain ⟨d,v,e⟩ := f
    refine ⟨_,dobla x d,CodexBPasoTernario.unidad x u d,fun p=>?_⟩
    have r := invierte (k:=d) p ⟨d,v,e⟩ ((quita x d).trans e.symm)
    have t := Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow v.ne' (by decide : 1<2)) l
    omega
  exact ⟨x,(CodexBIdentidad.shortcut ..).mpr ⟨0,0,rfl⟩,u,f⟩

theorem ajusta (u : x%3≠0) : ∃ d≤6, (2^d*x)%18=8 := by
  have e : x%9=1 ∨ x%9=2 ∨ x%9=4 ∨ x%9=5 ∨ x%9=7 ∨ x%9=8 := by omega
  rcases e with t|t|t|t|t|t
  · exact ⟨3,by decide,by norm_num;omega⟩
  · exact ⟨2,by decide,by norm_num;omega⟩
  · exact ⟨1,by decide,by norm_num;omega⟩
  · exact ⟨4,by decide,by norm_num;omega⟩
  · exact ⟨5,by decide,by norm_num;omega⟩
  exact ⟨6,by decide,by norm_num;omega⟩

theorem cubre (p : viajero a) (b h : ℕ) (l : 0<x) :
    ∃ n, Acierta a b h n ∧ Identicos x (pico n) := by
  obtain ⟨j,u⟩ := CodexBUmbralDeVentanas.unidad x l
  obtain ⟨y,g,t,q⟩ := fuera (CodexBCopiasEnProgresion.positivo l j) u
  obtain ⟨d,_,r⟩ := ajusta t
  have v : pico (2^d*y/18)=2^d*y := by unfold pico;omega
  refine ⟨2^d*y/18,(exacto p).mpr ?_,?_⟩
  · rw [v];exact ajeno q d
  rw [v]
  exact identicos_trans (QuinceMenos.adelante j x) (identicos_trans g (dobla y d))

theorem ocho : Identicos (pico 0) 1 :=
  (CodexBIdentidad.shortcut ..).mpr ⟨3,0,by simp [pico,iterar,T]⟩

theorem inicio (p : viajero a) (b h : ℕ) : Acierta a b h 0 := by
  apply (exacto p).mpr
  intro t
  have w : iterar 2 (pico 0)=2 := by simp [iterar,T,pico]
  have r := invierte (k:=2) t CodexBLaPruebaFinitaPorRelevos.dos
    (by rw [w];simp [iterar,T])
  exact (by decide : pico 0≠2) r

end CodexBTodaClaseTieneUnaUveDelOcho
#print axioms CodexBTodaClaseTieneUnaUveDelOcho.dobla
#print axioms CodexBTodaClaseTieneUnaUveDelOcho.ajeno
#print axioms CodexBTodaClaseTieneUnaUveDelOcho.fuera
#print axioms CodexBTodaClaseTieneUnaUveDelOcho.ajusta
#print axioms CodexBTodaClaseTieneUnaUveDelOcho.cubre
#print axioms CodexBTodaClaseTieneUnaUveDelOcho.ocho
#print axioms CodexBTodaClaseTieneUnaUveDelOcho.inicio
