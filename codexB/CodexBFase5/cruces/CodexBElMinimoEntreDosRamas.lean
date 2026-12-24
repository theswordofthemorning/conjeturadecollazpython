import CodexBTodasLasParejasPorLosVecinos

/- Codex B · R438. De N primeros encuentros entre vecinos se deducen los de las N+1 ramas tomadas dos a dos. El mínimo de las longitudes comunes es exacto. -/
namespace CodexBElMinimoEntreDosRamas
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2450000

variable {X D U : ℕ → ℕ}

structure Lista (H N : ℕ) (X D U : ℕ → ℕ) : Prop where
  fechas : ∀ i≤N, D i≤H ∧ iterar (D i) (X i)=2 ∧ Entrada (X i) (D i)
  orden : ∀ i<N, Orden (camino H (X i) (D i)) (camino H (X (i+1)) (D (i+1)))
  bordes : ∀ i<N, ∀ u, Comparte (camino H (X i) (D i))
      (camino H (X (i+1)) (D (i+1))) u ↔ u≤U i

def Cota (U : ℕ → ℕ) (i j u : ℕ) := ∀ k, i≤k → k<j → u≤U k

theorem capa (g : Lista H N X D U) (l : i<j) (b : j≤N) (u : ℕ) :
    Cota U i j u ↔ u≤D i ∧ u≤D j ∧
      iterar (D i-u) (X i) = iterar (D j-u) (X j) := by
  obtain ⟨h₁,v,_⟩ := g.fechas i (by omega)
  obtain ⟨h₂,w,_⟩ := g.fechas j b
  rw [←par h₁ h₂ (v.trans w.symm),
    cadena (R:=fun t=>camino H (X t) (D t)) g.orden l b]
  exact forall_congr' fun k=>forall_congr' fun _=>forall_congr' fun t=>
    (g.bordes k (by omega) u).symm

theorem posicion (g : Lista H N X D U) (l : i<j) (b : j≤N)
    (r : Cota U i j u) (p : i≤k) (t : k<j) (e : U k=u) :
    Comun (X i) (X j) (D i-u) (D j-u) := by
  obtain ⟨h₁,v,a⟩ := g.fechas i (by omega)
  obtain ⟨h₂,w,c⟩ := g.fechas j b
  obtain ⟨f,m,z⟩ := (capa g l b u).mp r
  have y := v.trans w.symm
  rw [minima a c h₁ h₂ y f m]
  refine ⟨(uve h₁ h₂ f m y).mpr z,?_⟩
  intro n t₁ t₂ t₃
  have q := (uve h₁ h₂ t₁ t₂ y).mp t₃
  have d := (capa g l b n).mpr ⟨t₁,t₂,q⟩
  exact (d _ p t).trans e.le

theorem minimo (U : ℕ → ℕ) (l : i<j) :
    ∃ k, i≤k ∧ k<j ∧ Cota U i j (U k) := by
  obtain ⟨k,t,h⟩ := Finset.exists_min_image (Finset.Ico i j) U
    (Finset.nonempty_Ico.mpr l)
  exact ⟨k,(Finset.mem_Ico.mp t).1,(Finset.mem_Ico.mp t).2,
    fun n a b=>h n (Finset.mem_Ico.mpr ⟨a,b⟩)⟩

theorem todas (g : Lista H N X D U) (l : i<j) (b : j≤N) :
    ∃ k, i≤k ∧ k<j ∧ Cota U i j (U k) ∧
      Comun (X i) (X j) (D i-U k) (D j-U k) := by
  obtain ⟨k,p,t,h⟩ := minimo U l
  exact ⟨k,p,t,h,posicion g l b h p t rfl⟩

end CodexBElMinimoEntreDosRamas
#print axioms CodexBElMinimoEntreDosRamas.capa
#print axioms CodexBElMinimoEntreDosRamas.posicion
#print axioms CodexBElMinimoEntreDosRamas.minimo
#print axioms CodexBElMinimoEntreDosRamas.todas
