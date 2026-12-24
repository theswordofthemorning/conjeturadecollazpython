import CodexBLaPrimeraUveEntreTodosLosDesfases

/- Codex B · R436. Orden de los tritos leídos desde el extremo común. El símbolo de fin impide que se atribuyan a una rama más fechas de las que tiene. -/
namespace CodexBOrdenPorTritosDesdeLaRaiz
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2450000

def camino (H x d k : ℕ) : ℤ :=
  if k<d then clave H x d%3^(k+1) else -1

def Orden (f g : ℕ → ℤ) := ∀ k, (∀ u<k, f u=g u) → f k≤g k
def Comparte (f g : ℕ → ℤ) (u : ℕ) := ∀ k<u, 0≤f k ∧ f k=g k

theorem hasta (H x d k : ℕ) : 0≤camino H x d k ↔ k<d := by
  unfold camino
  split
  · exact iff_of_true (Int.emod_nonneg _ (by positivity)) (by assumption)
  omega

theorem prefijo (H x i y j u : ℕ) :
    Comparte (camino H x i) (camino H y j) u ↔
      u ≤ i ∧ u≤j ∧ junta H x i y j u := by
  constructor
  · intro h
    have a : u ≤ i := by
      by_contra! w
      have := (hasta ..).mp (h i w).1
      omega
    have b : u≤j := by
      by_contra! w
      obtain ⟨l,t⟩ := h j w
      rw [t] at l
      have := (hasta ..).mp l
      omega
    refine ⟨a,b,?_⟩
    cases u with
    | zero => simp [junta,Int.ModEq]
    | succ u =>
      have t := (h u (by omega)).2
      rw [camino,camino,ite_eq_left (by omega : u < i),ite_eq_left (by omega : u<j)] at t
      exact t
  rintro ⟨a,b,t⟩ k e
  refine ⟨(hasta ..).mpr (by omega),?_⟩
  rw [camino,camino,ite_eq_left (by omega : k < i),ite_eq_left (by omega : k<j)]
  exact acorta t e

variable {F G J : ℕ → ℤ}

theorem entre (a : Orden F G) (b : Orden G J) (e : Comparte F J u) :
    Comparte F G u ∧ Comparte G J u := by
  have w (k : ℕ) (l : k<u) : F k=G k ∧ G k=J k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have v := a k (fun i t=>(ih i t (by omega)).1)
      have c := b k (fun i t=>(ih i t (by omega)).2)
      have := (e k l).2
      omega
  exact ⟨fun k l=>⟨(e k l).1,(w k l).1⟩,fun k l=>
    ⟨by rw [←(w k l).1];exact (e k l).1,(w k l).2⟩⟩

theorem pega (a : Comparte F G u) (b : Comparte G J u) : Comparte F J u :=
  fun k l=>⟨(a k l).1,(a k l).2.trans (b k l).2⟩

theorem vecinos (a : Orden F G) (b : Orden G J) :
    Comparte F J u ↔ Comparte F G u ∧ Comparte G J u :=
  ⟨entre a b,fun ⟨v,t⟩=>pega v t⟩

end CodexBOrdenPorTritosDesdeLaRaiz
#print axioms CodexBOrdenPorTritosDesdeLaRaiz.hasta
#print axioms CodexBOrdenPorTritosDesdeLaRaiz.prefijo
#print axioms CodexBOrdenPorTritosDesdeLaRaiz.entre
#print axioms CodexBOrdenPorTritosDesdeLaRaiz.pega
#print axioms CodexBOrdenPorTritosDesdeLaRaiz.vecinos
