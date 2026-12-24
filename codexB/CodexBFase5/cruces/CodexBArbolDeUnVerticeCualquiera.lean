import CodexBLasUvesAntesDeTodaVuelta

/- Codex B · R440. La compresión por vecinos también vale si el vértice de referencia no vuelve jamás. El encuentro de cada par aparece como vértice de un par vecino. -/
namespace CodexBArbolDeUnVerticeCualquiera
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2800000

variable {X D U : ℕ → ℕ}

structure Arbol (z H N : ℕ) (X D U : ℕ → ℕ) : Prop where
  fechas : ∀ i≤N, D i≤H ∧ iterar (D i) (X i)=z ∧ SinVuelta (X i) (D i)
  orden : ∀ i<N, Orden (camino H (X i) (D i)) (camino H (X (i+1)) (D (i+1)))
  bordes : ∀ i<N, ∀ u, Comparte (camino H (X i) (D i))
      (camino H (X (i+1)) (D (i+1))) u ↔ u≤U i

def vista (X D : ℕ → ℕ) (i u : ℕ) := iterar (D i-u) (X i)
def vertice (X D U : ℕ → ℕ) (k : ℕ) := vista X D k (U k)

theorem al_dos (g : Lista H N X D U) : Arbol 2 H N X D U := by
  refine ⟨fun i t=>?_,g.orden,g.bordes⟩
  obtain ⟨a,b,c⟩ := g.fechas i t
  exact ⟨a,b,previas c⟩

theorem capa (g : Arbol z H N X D U) (l : i<j) (b : j≤N) (u : ℕ) :
    Cota U i j u ↔ u≤D i ∧ u≤D j ∧ vista X D i u=vista X D j u := by
  obtain ⟨h₁,v,_⟩ := g.fechas i (by omega)
  obtain ⟨h₂,w,_⟩ := g.fechas j b
  unfold vista
  rw [←par h₁ h₂ (v.trans w.symm),
    cadena (R:=fun t=>camino H (X t) (D t)) g.orden l b]
  exact forall_congr' fun k=>forall_congr' fun _=>forall_congr' fun t=>
    (g.bordes k (by omega) u).symm

theorem posicion (g : Arbol z H N X D U) (l : i<j) (b : j≤N)
    (r : Cota U i j (U k)) (p : i≤k) (t : k<j) :
    Comun (X i) (X j) (D i-U k) (D j-U k) ∧
    vista X D i (U k)=vertice X D U k := by
  obtain ⟨h₁,v,a⟩ := g.fechas i (by omega)
  obtain ⟨h₂,w,c⟩ := g.fechas j b
  obtain ⟨f,m,s⟩ := (capa g l b (U k)).mp r
  have y := v.trans w.symm
  rw [CodexBLasUvesAntesDeTodaVuelta.minima a c h₁ h₂ y f m]
  refine ⟨⟨(uve h₁ h₂ f m y).mpr s,?_⟩,?_⟩
  · intro n t₁ t₂ t₃
    have q := (uve h₁ h₂ t₁ t₂ y).mp t₃
    exact (capa g l b n).mpr ⟨t₁,t₂,q⟩ _ p t
  rcases p.eq_or_lt with rfl|o
  · rfl
  exact ((capa g o (by omega) _).mp (fun i q h=>r _ q (by omega))).2.2

theorem vecino (g : Arbol z H N X D U) (l : k<N) :
    Comun (X k) (X (k+1)) (D k-U k) (D (k+1)-U k) := by
  have t : Cota U k (k+1) (U k) := by
    intro i a b
    rw [show i=k by omega]
  exact (posicion g (by omega) l t le_rfl (by omega)).1

theorem solo_vecinos (g : Arbol z H N X D U) (l : i<j) (b : j≤N) :
    ∃ k, i≤k ∧ k<j ∧ Cota U i j (U k) ∧
    Comun (X i) (X j) (D i-U k) (D j-U k) ∧ vista X D i (U k)=vertice X D U k := by
  obtain ⟨k,p,t,h⟩ := CodexBElMinimoEntreDosRamas.minimo U l
  exact ⟨k,p,t,h,posicion g l b h p t⟩

end CodexBArbolDeUnVerticeCualquiera
#print axioms CodexBArbolDeUnVerticeCualquiera.al_dos
#print axioms CodexBArbolDeUnVerticeCualquiera.capa
#print axioms CodexBArbolDeUnVerticeCualquiera.posicion
#print axioms CodexBArbolDeUnVerticeCualquiera.vecino
#print axioms CodexBArbolDeUnVerticeCualquiera.solo_vecinos
