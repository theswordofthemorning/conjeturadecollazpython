import CodexBUnaUveMenosQueSemillas

/- Codex B · R447. Dos semillas admiten un primer encuentro mínimo en ambas coordenadas si y sólo si comparten una posición sin ninguna vuelta previa. La relación es transitiva. -/
namespace CodexBLaRelacionDePrimerEncuentro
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
open CodexBLaUnicaRepeticionDeUnVertice (despues separadas baja inicia semilla)
open CodexBElPrecioExactoDeTodasLasUves (Unicas origenes cruces dobles propio cuenta_cruces)
open CodexBEncuentroDieciseis (viajero)
open CodexBEntradaPorCapa (resto)
open CodexBCadaVecinoAportaUnaUveDistinta (bifurcacion exacto inyectiva)
open CodexBOrdenarCualquierConjuntoDeRamas (Enumera ordenada borde)
open CodexBUnaUveMenosQueSemillas (Hasta Todos uves Viajeros simetria)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2850000

def Juntas (x y : ℕ) := ∃ z, Hasta x z ∧ Hasta y z

theorem inicio (x : ℕ) : Hasta x x :=
  ⟨0,by rw [iterar],fun a l=>by omega⟩

theorem sigue (w : Hasta x y) (v : Hasta y z) : Hasta x z := by
  obtain ⟨i,rfl,h⟩ := w
  obtain ⟨j,g,t⟩ := v
  refine ⟨i+j,by rw [sumar,g],?_⟩
  intro a l b m e
  by_cases r : a < i
  · exact h a r b m e
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : i≤a)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : i≤b)
  rw [sumar,sumar] at e
  exact t _ (by omega) _ (by omega) e

theorem orden (g : SinVuelta x j) (p : i≤j) : Hasta (iterar i x) (iterar j x) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p
  refine ⟨k,(sumar ..).symm,?_⟩
  intro a b c d e
  rw [←sumar,←sumar] at e
  exact g _ (by omega) _ (by omega) e

theorem comparables (t : Hasta x y) (w : Hasta x z) : Hasta y z ∨ Hasta z y := by
  obtain ⟨i,rfl,g⟩ := t
  obtain ⟨j,rfl,h⟩ := w
  rcases le_total i j with a|a
  · exact Or.inl (orden h a)
  exact Or.inr (orden g a)

theorem reflexiva (x : ℕ) : Juntas x x := ⟨x,inicio x,inicio x⟩
theorem sim (g : Juntas x y) : Juntas y x := by
  obtain ⟨z,h,k⟩ := g
  exact ⟨z,k,h⟩

theorem trans (g : Juntas x y) (h : Juntas y z) : Juntas x z := by
  obtain ⟨a,u,v⟩ := g
  obtain ⟨b,t,r⟩ := h
  rcases comparables v t with e|e
  · exact ⟨b,sigue u e,r⟩
  exact ⟨a,u,sigue r e⟩

theorem gira (w : iterar (i+k) x = iterar i x) (n : ℕ) :
    iterar (i+n*k) x = iterar i x := by
  induction n with
  | zero => rw [zero_mul,add_zero]
  | succ n ih => rw [Nat.succ_mul,←add_assoc,sumar (i+n*k),ih,←sumar,w]

theorem previa (h : Comun x y i j) : SinVuelta x i := by
  intro a t b l e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l.le
  have r := gira e.symm i
  have u := Nat.le_mul_of_pos_right i (show 0<k by omega)
  obtain ⟨v,w⟩ := Nat.exists_eq_add_of_le (by omega : i≤a+i*k)
  rw [w,sumar,h.1,←sumar] at r
  have := h.2 a (j+v) r.symm
  omega

theorem una (h : Comun x y i j) : Juntas x y :=
  ⟨_,⟨i,rfl,previa h⟩,⟨j,h.1.symm,previa (simetria h)⟩⟩

theorem existe (g : Juntas x y) : ∃ i j, Comun x y i j := by
  classical
  obtain ⟨z,⟨a,u,t⟩,⟨b,v,r⟩⟩ := g
  let s := (range (a+1)).filter fun k=>k≤b ∧ junta (a+b) x a y b k
  have f : 0∈s := mem_filter.mpr ⟨mem_range.mpr (by omega),by simp [junta,Int.ModEq]⟩
  obtain ⟨k,l,h⟩ := exists_max_image s id ⟨0,f⟩
  obtain ⟨e,p,q⟩ := mem_filter.mp l
  have m := mem_range.mp e
  have c := CodexBLasUvesAntesDeTodaVuelta.minima t r (by omega : a≤a+b) (by omega)
    (u.trans v.symm) (by omega : k≤a) p
  exact ⟨_,_,c.mpr ⟨q,fun n i j w=>h n (mem_filter.mpr ⟨mem_range.mpr (by omega),j,w⟩)⟩⟩

theorem ambas : Juntas x y ↔ ∃ i j, Comun x y i j :=
  ⟨existe,fun ⟨_,_,e⟩=>una e⟩

end CodexBLaRelacionDePrimerEncuentro
#print axioms CodexBLaRelacionDePrimerEncuentro.inicio
#print axioms CodexBLaRelacionDePrimerEncuentro.sigue
#print axioms CodexBLaRelacionDePrimerEncuentro.orden
#print axioms CodexBLaRelacionDePrimerEncuentro.comparables
#print axioms CodexBLaRelacionDePrimerEncuentro.reflexiva
#print axioms CodexBLaRelacionDePrimerEncuentro.sim
#print axioms CodexBLaRelacionDePrimerEncuentro.trans
#print axioms CodexBLaRelacionDePrimerEncuentro.gira
#print axioms CodexBLaRelacionDePrimerEncuentro.previa
#print axioms CodexBLaRelacionDePrimerEncuentro.una
#print axioms CodexBLaRelacionDePrimerEncuentro.existe
#print axioms CodexBLaRelacionDePrimerEncuentro.ambas
