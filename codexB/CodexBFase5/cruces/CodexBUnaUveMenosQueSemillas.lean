import CodexBOrdenarCualquierConjuntoDeRamas

/- Codex B · R446. En cualquier conjunto finito no vacío de viajeros que comparten un punto sin repeticiones previas, el número de primeras V distintas es el de semillas menos uno. -/
namespace CodexBUnaUveMenosQueSemillas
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 3200000

variable {X D U : ℕ → ℕ} {S : Finset ℕ}

def Hasta (x z : ℕ) := ∃ i, iterar i x=z ∧ SinVuelta x i
def Todos (S : Finset ℕ) (z : ℕ) := ∀ x∈S, Hasta x z
def uves (S : Finset ℕ) : Set ℕ :=
  {w | ∃ x∈S, ∃ y∈S, x≠y ∧ ∃ i j, Comun x y i j ∧ iterar i x=w}
def Viajeros (S : Finset ℕ) := ∀ x∈S, viajero x

theorem simetria (w : Comun x y i j) : Comun y x j i :=
  ⟨w.1.symm,fun a b e=>(w.2 b a e.symm).symm⟩

theorem existe (p : #S=N+1) (a : Todos S z) :
    ∃ H X D U, Enumera S N X ∧ Arbol z H N X D U := by
  classical
  have f : ∀ x, ∃ d, x∈S → iterar d x=z ∧ SinVuelta x d := by
    intro x
    by_cases h : x∈S
    · obtain ⟨d,e⟩ := a x h
      exact ⟨d,fun _=>e⟩
    exact ⟨0,fun t=>(h t).elim⟩
  choose d e using f
  let H := S.sup d
  obtain ⟨X,v,h⟩ := ordenada p (fun x=>camino H x (d x))
  choose U t using (fun i=>borde H (X i) (d (X i)) (X (i+1)) (d (X (i+1))))
  refine ⟨H,X,fun i=>d (X i),U,v,⟨?_,h,fun i _=>t i⟩⟩
  intro i l
  have r := (v.2 (X i)).mpr ⟨i,l,rfl⟩
  exact ⟨le_sup (f:=d) r,e _ r⟩

theorem conjunto (v : Enumera S N X) (g : Arbol z H N X D U) :
    uves S=↑(vertices N X D U) := by
  ext w
  change w∈uves S ↔ w∈vertices N X D U
  rw [son g]
  constructor
  · rintro ⟨x,r,y,t,h,a,b,k,e⟩
    obtain ⟨i,p,rfl⟩ := (v.2 _).mp r
    obtain ⟨j,q,rfl⟩ := (v.2 _).mp t
    rcases lt_trichotomy i j with l|rfl|l
    · exact ⟨i,j,a,b,l,q,k,e⟩
    · exact (h rfl).elim
    exact ⟨j,i,b,a,l,p,simetria k,k.1.symm.trans e⟩
  rintro ⟨i,j,a,b,l,q,k,e⟩
  have p := l.le.trans q
  exact ⟨X i,(v.2 _).mpr ⟨i,p,rfl⟩,X j,(v.2 _).mpr ⟨j,q,rfl⟩,
    fun h=>l.ne (v.1 i j p q h),a,b,k,e⟩

theorem cuenta (p : S.Nonempty) (u : Viajeros S) (a : Todos S z) :
    (uves S).Finite ∧ (uves S).ncard+1=#S := by
  have q := card_pos.mpr p
  obtain ⟨H,X,D,U,v,g⟩ := existe (by omega : #S=#S-1+1) a
  have h := exacto g (fun i l=>u _ ((v.2 _).mpr ⟨i,l,rfl⟩)) v.1
  rw [conjunto v g,Set.ncard_coe_finset,h,Nat.sub_add_cancel q]
  exact ⟨finite_toSet _,rfl⟩

end CodexBUnaUveMenosQueSemillas
#print axioms CodexBUnaUveMenosQueSemillas.simetria
#print axioms CodexBUnaUveMenosQueSemillas.existe
#print axioms CodexBUnaUveMenosQueSemillas.conjunto
#print axioms CodexBUnaUveMenosQueSemillas.cuenta
