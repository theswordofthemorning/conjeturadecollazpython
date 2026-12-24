import CodexBDosALaAltura

/- Codex B · R498. El conjunto de pesos de todas las ramas de la fila de longitud dada se obtiene por la inversa exacta de T. -/
namespace CodexBElLectorInversoDeLaFila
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


def opciones : ℕ → ℕ → List ℕ
  | 0,z => if z%18=8 then [0] else []
  | k+1,z => opciones k (2*z) ++ if z%3=2 then
      (opciones k (2*z/3)).map (·+1) else []

theorem salida {x z : ℕ} (p : T x=z) :
    (x=2*z ∧ x%2=0) ∨ (z%3=2 ∧ x=2*z/3 ∧ x%2=1) := by
  unfold T at p
  split at p <;> omega

theorem inversa (k z P : ℕ) :
    P∈opciones k z ↔ ∃ n, iterar k (pico n)=z ∧ peso k (pico n)=P := by
  induction k generalizing z P with
  | zero =>
    rw [opciones]
    split
    · simp only [List.mem_singleton,iterar,peso,pico]
      exact ⟨fun p=>⟨z/18,by omega,by omega⟩,fun ⟨_,_,g⟩=>g.symm⟩
    simp only [List.not_mem_nil,iterar,peso,pico]
    exact ⟨False.elim,fun ⟨n,v,_⟩=>by omega⟩
  | succ k ih =>
    have w (x : ℕ) : peso 1 x=x%2 := by simp [peso]
    rw [opciones,List.mem_append,ih]
    constructor
    · rintro (⟨n,e,g⟩|u)
      · exact ⟨n,by rw [paso,e,pares], by rw [Cota.sumaPeso,w,g,e];omega⟩
      split at u
      · obtain ⟨p,t,rfl⟩ := List.mem_map.mp u
        obtain ⟨n,e,g⟩ := (ih ..).mp t
        exact ⟨n,by rw [paso,e,T,ite_eq_right (by omega)];omega,
          by rw [Cota.sumaPeso,w,e,g];omega⟩
      exact (List.not_mem_nil u).elim
    rintro ⟨n,e,rfl⟩
    rw [paso] at e
    rw [Cota.sumaPeso,w]
    rcases salida e with ⟨g,h⟩|⟨t,g,h⟩
    · rw [h,add_zero]
      exact Or.inl ⟨n,g,rfl⟩
    rw [h,ite_eq_left t]
    exact Or.inr (List.mem_map.mpr ⟨_,(ih ..).mpr ⟨n,g,rfl⟩,rfl⟩)

def comunes (k n : ℕ) := (opciones k (2*pico n)).filter
  fun p=>((opciones k (12*n+5)).map (·+1)).contains p

def Par (k P n : ℕ) :=
  ∃ x y, iterar k (pico x)=2*pico n ∧ iterar k (pico y)=12*n+5 ∧
    peso (k+1) (pico x)=P ∧ peso (k+1) (pico y)=P

theorem test (k n P : ℕ) : P∈comunes k n ↔ Par k P n := by
  have w (x : ℕ) : peso 1 x=x%2 := by simp [peso]
  rw [comunes,List.mem_filter,List.contains_iff_mem,List.mem_map,inversa]
  constructor
  · rintro ⟨⟨x,f,g⟩,p,l,rfl⟩
    obtain ⟨y,t,e⟩ := (inversa ..).mp l
    exact ⟨x,y,f,t,by rw [Cota.sumaPeso,w,f,g];omega,by rw [Cota.sumaPeso,w,t,e];omega⟩
  rintro ⟨x,y,f,t,g,e⟩
  rw [Cota.sumaPeso,w,f] at g
  rw [Cota.sumaPeso,w,t] at e
  exact ⟨⟨x,f,by omega⟩,_,(inversa ..).mpr ⟨y,t,rfl⟩,by omega⟩

end CodexBElLectorInversoDeLaFila
#print axioms CodexBElLectorInversoDeLaFila.salida
#print axioms CodexBElLectorInversoDeLaFila.inversa
#print axioms CodexBElLectorInversoDeLaFila.test
