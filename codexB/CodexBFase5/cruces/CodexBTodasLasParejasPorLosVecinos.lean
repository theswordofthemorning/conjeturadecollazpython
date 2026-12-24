import CodexBOrdenPorTritosDesdeLaRaiz

/- Codex B · R437. En una lista ordenada basta comparar vecinos. Un prefijo común de dos extremos equivale a que cada enlace intermedio lo comparta. -/
namespace CodexBTodasLasParejasPorLosVecinos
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2450000

variable {F G J : ℕ → ℤ} {R : ℕ → ℕ → ℤ}

theorem reflexiva (F : ℕ → ℤ) : Orden F F := fun _ _=>le_rfl

theorem trans (a : Orden F G) (b : Orden G J) : Orden F J := by
  intro k e
  have w (i : ℕ) (l : i<k) : F i=G i ∧ G i=J i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have r := a i (fun m t=>(ih m t (by omega)).1)
      have s := b i (fun m t=>(ih m t (by omega)).2)
      have := e i l
      omega
  exact (a k (fun i t=>(w i t).1)).trans (b k (fun i t=>(w i t).2))

theorem total (F G : ℕ → ℤ) : Orden F G ∨ Orden G F := by
  by_cases u : Orden F G
  · exact Or.inl u
  right
  unfold Orden at u
  push Not at u
  obtain ⟨k,a,b⟩ := u
  intro i h
  rcases lt_trichotomy i k with l|rfl|l
  · exact (a i l).symm.le
  · exact b.le
  have := h k l
  omega

theorem orden (g : ∀ k, k<N → Orden (R k) (R (k+1))) (t : i≤j) (b : j≤N) :
    Orden (R i) (R j) := by
  induction j, t using Nat.le_induction with
  | base => exact reflexiva _
  | succ j h ih => exact trans (ih (by omega)) (g j (by omega))

theorem cadena (g : ∀ k, k<N → Orden (R k) (R (k+1))) (t : i<j) (b : j≤N) :
    Comparte (R i) (R j) u ↔ ∀ k, i≤k → k<j → Comparte (R k) (R (k+1)) u := by
  constructor
  · intro a k l r
    have y := (entre (orden g l (by omega)) (orden g r.le b) a).2
    exact (entre (g k (by omega)) (orden g r b) y).1
  intro a
  induction j, t using Nat.le_induction with
  | base => exact a i le_rfl (by omega)
  | succ j t ih =>
    have f := ih (by omega) (fun k l r=>a k l (by omega))
    exact pega f (a j (by omega) (by omega))

theorem par (h : i≤H) (l : j≤H) (w : iterar i x = iterar j y) :
    Comparte (camino H x i) (camino H y j) u ↔
    u ≤ i ∧ u≤j ∧ iterar (i-u) x = iterar (j-u) y := by
  rw [CodexBOrdenPorTritosDesdeLaRaiz.prefijo]
  apply and_congr_right
  intro a
  apply and_congr_right
  intro c
  exact uve h l a c w

end CodexBTodasLasParejasPorLosVecinos
#print axioms CodexBTodasLasParejasPorLosVecinos.reflexiva
#print axioms CodexBTodasLasParejasPorLosVecinos.trans
#print axioms CodexBTodasLasParejasPorLosVecinos.total
#print axioms CodexBTodasLasParejasPorLosVecinos.orden
#print axioms CodexBTodasLasParejasPorLosVecinos.cadena
#print axioms CodexBTodasLasParejasPorLosVecinos.par
