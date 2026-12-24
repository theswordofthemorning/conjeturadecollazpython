import CodexBArbolDeUnVerticeCualquiera

/- Codex B · R441. Los vértices de todas las primeras V son exactamente la imagen de la lista de vecinos. La longitud común se recupera del propio vértice. -/
namespace CodexBCuantosVerticesTieneElMapa
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBCopiasEnProgresion (positivo)
open CodexBDosBloquesDeParidad (Iguales criterio)
open IgualdadIdentitaria (Identicos LlegaA1 Collatz llega_a_1_iff)
open CodexBUnDigitoEnTresFechas (tinta Lee Admite Siempre separa parte)
open CodexBLaEntradaPorElCuatro (Entrada)
open CodexBNumeradorDeLaPrimeraEntrada (extremo num)
open CodexBLosTritosLeenHaciaAtras (ultima atras prefijo sufijo)
open CodexBLaIgualdadIdentitariaSinHipotesis (cruce)
open CodexBElRelojDeDosViajeros (PrimeraV centro)
open CodexBElDenominadorExactoDeUnaUve (certificado)
open CodexBCuantosPasosSeCancelan (recta tritos misma cancela cola)
open CodexBUnaCoordenadaParaTodasLasUves (clave junta equivale misma_capa uve ramas cambio_escala)
open CodexBElArbolDeLosNumeradores (etiqueta numeradores trunca retrocede)
open CodexBTriangulacionPorCapas (ultimo juntos bifurca paso_atras triangula)
open CodexBLaPrimeraUveEntreTodosLosDesfases (Comun lleva alinea minima acorta corte)
open CodexBOrdenPorTritosDesdeLaRaiz (camino Orden Comparte entre pega vecinos)
open CodexBTodasLasParejasPorLosVecinos (cadena par)
open CodexBElMinimoEntreDosRamas (Lista Cota)
open CodexBLasUvesAntesDeTodaVuelta (SinVuelta previas libre desfase_unico)
open CodexBArbolDeUnVerticeCualquiera (Arbol vista vertice al_dos vecino solo_vecinos)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2450000

variable {X D U : ℕ → ℕ}

def vertices (N : ℕ) (X D U : ℕ → ℕ) := (range N).image (vertice X D U)

theorem unico (g : Comun x y i j) (h : Comun x y a b) : i=a ∧ j=b := by
  have t := g.2 a b h.1
  have r := h.2 i j g.1
  omega

theorem son (g : Arbol z H N X D U) :
    w∈vertices N X D U ↔ ∃ i j a b, i<j ∧ j≤N ∧ Comun (X i) (X j) a b ∧ iterar a (X i)=w := by
  simp only [vertices,mem_image,mem_range]
  constructor
  · rintro ⟨k,t,rfl⟩
    exact ⟨k,k+1,_,_,by omega,t,vecino g t,rfl⟩
  rintro ⟨i,j,a,b,l,t,r,e⟩
  obtain ⟨k,p,u,_,c,h⟩ := solo_vecinos g l t
  obtain ⟨rfl,rfl⟩ := unico r c
  exact ⟨k,by omega,h.symm.trans e⟩

theorem maximo (N : ℕ) (X D U : ℕ → ℕ) : #(vertices N X D U)≤N :=
  card_image_le.trans (card_range N).le

theorem ambos (g : Arbol z H N X D U) (l : i<N) :
    U i≤D i ∧ U i≤D (i+1) ∧
    vertice X D U i=vista X D (i+1) (U i) := by
  have c := (g.bordes i l (U i)).mpr le_rfl
  obtain ⟨h,v,_⟩ := g.fechas i l.le
  obtain ⟨w,t,_⟩ := g.fechas (i+1) l
  exact (par h w (v.trans t.symm)).mp c

theorem fecha (g : Arbol z H N X D U) (l : i<N) :
    iterar (U i) (vertice X D U i)=z ∧ SinVuelta (vertice X D U i) (U i) := by
  have h := (ambos g l).1
  obtain ⟨_,t,r⟩ := g.fechas i l.le
  unfold vertice vista
  rw [←sumar,Nat.sub_add_cancel h]
  refine ⟨t,?_⟩
  intro a p b q e
  rw [←sumar,←sumar] at e
  exact r _ (by omega) _ (by omega) e

theorem unica_altura (g : Arbol z H N X D U) (l : i<N) (t : j<N)
    (e : vertice X D U i=vertice X D U j) : U i=U j := by
  obtain ⟨u,f⟩ := fecha g l
  obtain ⟨v,h⟩ := fecha g t
  rw [e] at u f
  rcases lt_trichotomy (U i) (U j) with w|w|w
  · exact (h _ w _ w (u.trans v.symm)).elim
  · exact w
  exact (f _ w _ w (v.trans u.symm)).elim

end CodexBCuantosVerticesTieneElMapa
#print axioms CodexBCuantosVerticesTieneElMapa.unico
#print axioms CodexBCuantosVerticesTieneElMapa.son
#print axioms CodexBCuantosVerticesTieneElMapa.maximo
#print axioms CodexBCuantosVerticesTieneElMapa.ambos
#print axioms CodexBCuantosVerticesTieneElMapa.fecha
#print axioms CodexBCuantosVerticesTieneElMapa.unica_altura
