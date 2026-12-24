import CodexBCuantosVerticesTieneElMapa

/- Codex B · R442. Si el mismo vértice figura dos veces en los vecinos, la primera frontera empieza en el propio vértice usado como semilla. -/
namespace CodexBLaUnicaRepeticionDeUnVertice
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
open CodexBCuantosVerticesTieneElMapa (vertices son maximo ambos fecha unica_altura)
open CodexBArbolDeUnVerticeCualquiera (capa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 3150000

variable {X D U : ℕ → ℕ}

theorem despues (g : Arbol z H N X D U) (l : i<j) (b : j≤N)
    (a : u<D i) (t : u≤D j) (w : vista X D i u=vista X D j u) :
    u<D j := by
  have v := CodexBTodasLasParejasPorLosVecinos.orden
    (R:=fun n=>camino H (X n) (D n)) g.orden l.le b
  obtain ⟨h,p,_⟩ := g.fechas i (by omega)
  obtain ⟨k,r,_⟩ := g.fechas j b
  have s := (par h k (p.trans r.symm)).mpr ⟨a.le,t,w⟩
  have c := v u (fun k q=>(s k q).2)
  exact (CodexBOrdenPorTritosDesdeLaRaiz.hasta ..).mp
    (((CodexBOrdenPorTritosDesdeLaRaiz.hasta ..).mpr a).trans c)

theorem separadas (g : Arbol z H N X D U) (l : i<j) (b : j≤N)
    (a : u<D i) (t : u<D j) (e : U i=u) :
    vista X D i (u+1)≠vista X D j (u+1) := by
  intro w
  have v := (capa g l b (u+1)).mpr ⟨a,t,w⟩ i le_rfl l
  omega

theorem baja (l : u<D i) (X : ℕ → ℕ) :
    T (vista X D i (u+1))=vista X D i u := paso_atras l _

theorem inicia (g : Arbol z H N X D U) (l : i<j) (b : j<N)
    (e : vertice X D U i=vertice X D U j) : U i=D i := by
  have c := unica_altura g (by omega) b e
  have v := (ambos g (by omega : i<N)).1
  obtain ⟨u,t,w⟩ := ambos g b
  have r : vista X D i (U i)=vista X D j (U i) := by
    change vertice X D U i=_
    rw [e,c];rfl
  have h : vista X D i (U i)=vista X D (j+1) (U i) := by
    change vertice X D U i=_
    rw [e,c];exact w
  by_contra! d
  have a : U i<D i := by omega
  have f := despues g l b.le a (by omega) r
  have z := despues g (by omega : i<j+1) b a (by omega) h
  have p := bifurca
    (show T (vista X D i (U i+1))=T (vista X D j (U i+1)) by rw [baja a,baja f,r])
    (show T (vista X D i (U i+1))=T (vista X D (j+1) (U i+1)) by rw [baja a,baja z,h])
  exact p.elim (separadas g l b.le a f rfl)
    (fun o=>o.elim (separadas g (by omega) b a z rfl)
      (separadas g (by omega) b f z c.symm))

theorem semilla (g : Arbol z H N X D U) (l : i<j) (b : j<N)
    (e : vertice X D U i=vertice X D U j) : vertice X D U i=X i := by
  rw [vertice,vista,inicia g l b e,Nat.sub_self,iterar]

end CodexBLaUnicaRepeticionDeUnVertice
#print axioms CodexBLaUnicaRepeticionDeUnVertice.despues
#print axioms CodexBLaUnicaRepeticionDeUnVertice.separadas
#print axioms CodexBLaUnicaRepeticionDeUnVertice.baja
#print axioms CodexBLaUnicaRepeticionDeUnVertice.inicia
#print axioms CodexBLaUnicaRepeticionDeUnVertice.semilla
