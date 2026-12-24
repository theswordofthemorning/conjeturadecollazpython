import CodexBElPeriodoCabeEnElGrafo

/- Codex B · R477. Un grafo cerrado y la prueba finita de que sólo el 2 es entrada periódica certifican la llegada a 1 de toda una muestra. -/
namespace CodexBLaPruebaFinitaPorRelevos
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
open CodexBUnaSalidaPorCadaClaseQueEscapa (Ajenas Incluye Divergen Exacta cualquier_capa vienen criterio monotona resultado nulo finito)
open CodexBElMapaCompletoDeLasCandidatas (Todas monotonia mismas plena vistas_todas numero dos_partes)
open CodexBCadaCandidataPeriodicaEsUnaEntrada (Entrada presente propaga previo_en entra clasifica)
open CodexBElPeriodoCabeEnElGrafo (Gira acotada)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M : ℕ} {C S A B Z : Finset ℕ}
set_option maxHeartbeats 2450000


def Certifica (S : Finset ℕ) (k : ℕ) := salidas S k=∅ ∧
  ∀ z∈candidatos S k, Gira S k z → z=2

theorem dos : Periodico 2 := ⟨2,by decide,by simp [iterar,T]⟩

theorem unico (p : Periodico (iterar i x)) (q : Periodico (iterar j x))
    (a : SinVuelta x i) (b : SinVuelta x j) : i=j := by
  rcases lt_trichotomy i j with l|l|l
  · exact (ajeno b l p).elim
  · exact l
  exact (ajeno a l q).elim

theorem aparece (h : Repite x) : ∃ i, SinVuelta x i ∧ Periodico (iterar i x) := by
  classical
  obtain ⟨a,b,l,t⟩ := h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l.le
  rw [sumar] at t
  have u : Periodico (iterar a x) := ⟨d,by omega,t.symm⟩
  have v : corte x (a+1)≤a := Nat.find_min' (CodexBElPrecioDeUnCicloDesconocido.existe x (a+1))
    (Or.inr u)
  obtain ⟨_,s,p⟩ := propiedades x (a+1)
  exact ⟨_,s,p.resolve_left (by omega)⟩

theorem solo_dos (p : Viajeros S) (g : ∀ x∈S, LlegaA1 x) (t : Entrada S z) : z=2 := by
  obtain ⟨u,x,l,i,rfl,h⟩ := t
  obtain ⟨j,w,r⟩ := CodexBElDeficitQueNuncaDisminuye.dos (p _ l) (g _ l)
  have v : Periodico (iterar j x) := by rw [w]; exact dos
  rw [unico u v h r,w]

theorem llega (f : ∀ x∈S, Repite x) (u : ∀ z, Entrada S z → z=2) :
    ∀ x∈S, LlegaA1 x := by
  intro x l
  obtain ⟨i,t,h⟩ := aparece (f x l)
  have v := u _ ⟨h,x,l,i,rfl,t⟩
  exact (llega_a_1_iff x).mpr ((CodexBIdentidad.shortcut ..).mpr
    ⟨i,1,by rw [v];simp [iterar,T]⟩)

theorem minimo (h : salidas S k=∅) : Minima S k := by
  intro j
  rw [h,card_empty]
  omega

theorem exacto (p : Viajeros S) : Certifica S k ↔ salidas S k=∅ ∧ ∀ x∈S, LlegaA1 x := by
  constructor
  · rintro ⟨h,w⟩
    refine ⟨h,llega (finito.mp ⟨k,h⟩) ?_⟩
    intro z g
    obtain ⟨u,t⟩ := (acotada p (minimo h)).mp g
    exact w _ u t
  rintro ⟨h,t⟩
  exact ⟨h,fun z v r=>solo_dos p t ((acotada p (minimo h)).mpr ⟨v,r⟩)⟩

theorem termina (p : Viajeros S) :
    (∃ k, Certifica S k) ↔ ∀ x∈S, LlegaA1 x := by
  constructor
  · rintro ⟨k,g⟩
    exact ((exacto p).mp g).2
  intro h
  have q : ∀ x∈S, Repite x := by
    intro x t
    obtain ⟨i,e,_⟩ := CodexBElDeficitQueNuncaDisminuye.dos (p _ t) (h _ t)
    exact ⟨i,i+2,by omega,by rw [sumar,e];simp [iterar,T]⟩
  obtain ⟨k,u⟩ := finito.mpr q
  exact ⟨k,(exacto p).mpr ⟨u,h⟩⟩

end CodexBLaPruebaFinitaPorRelevos
#print axioms CodexBLaPruebaFinitaPorRelevos.dos
#print axioms CodexBLaPruebaFinitaPorRelevos.unico
#print axioms CodexBLaPruebaFinitaPorRelevos.aparece
#print axioms CodexBLaPruebaFinitaPorRelevos.solo_dos
#print axioms CodexBLaPruebaFinitaPorRelevos.llega
#print axioms CodexBLaPruebaFinitaPorRelevos.minimo
#print axioms CodexBLaPruebaFinitaPorRelevos.exacto
#print axioms CodexBLaPruebaFinitaPorRelevos.termina
