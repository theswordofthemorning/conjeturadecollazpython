import CodexBElPeriodoLlegaAlSegundo

/- Codex B · R356. Si cuatro primeros índices son pequeños, el tercero admite una rotación que contradice la condición de primera pareja. -/
namespace CodexBElCuartoObligaAGirar
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBLaDistanciaEntreCambios (intervalo)
open CodexBElSiguienteSegundoIndice (orden otra salto basico crece)
open CodexBTresBloquesDobles (Doble gira)
open CodexBGirarAdelantaLaPareja (desde doble no_gira)
open CodexBFibonacciEnLasPrimerasParejas (Banda Escala tres dos)
open CodexBPrimerAnchoSinRepetidos (Separa)
open CodexBUnaSolaParejaAdelanta (existe)
open CodexBElInicioDeCadaCambio (Cambio aparece cambia exactamente comienzo)
open Finset Classical
open CodexBCuantasParejasTomaUnaSemilla (posicion cuadrado lista cambios)
open CodexBLongitudDeUnaCopia (por_fecha copia)
open CodexBDosBloquesDeParidad (criterio)
open CodexBLaUltimaAlarmaAparente (tope fin ultima limpio)
open CodexBCuantasParejasTomaUnaSemilla (primer)
open CodexBElInicioDeCadaCambio (unica)
open CodexBElPeriodoBreveDelCentro (Cerca Tramo copia_a diferentes paso comun empuja)
open CodexBLaFronteraIzquierda (anterior solo_una ultimo dos_juntas)
open CodexBCuatroConIndicePequeno (Cortas Buena cuatro a_lo_sumo_dos)
open CodexBElPeriodoLlegaAlSegundo (pasa quedan)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k n p q r t a b u v h g d N B : ℕ}
set_option maxHeartbeats 2950000

theorem ciclo_de_texto (e : Doble s p) (h : Doble s q)
    (_l : 0<a) (u : a<p) (w : p<q)
    (b : ∀ z<q-p, s z=s (z+a))
    (c : ∀ z<a, s z=s (z+(p-a))) :
    ∀ z<p, s z=s (a+z) := by
  have d : ∀ z, z+a<p → s z=s (z+a) := by
    intro z k
    induction z using Nat.strong_induction_on with
    | h z ih =>
      by_cases v : z<q-p
      · exact b z v
      have y := ih (z-(q-p)) (by omega) (by omega)
      have y₁ := CodexBTresBloquesDobles.reduce e h w (i:=z-(q-p)) (by omega)
      have y₂ := CodexBTresBloquesDobles.reduce e h w (i:=z-(q-p)+a) (by omega)
      rw [show z-(q-p)+(q-p)=z by omega] at y₁
      rw [show z-(q-p)+a+(q-p)=z+a by omega] at y₂
      exact y₁.symm.trans (y.trans y₂)
  intro z v
  by_cases k : z+a<p
  · rw [add_comm];exact d z k
  have t := c (z+a-p) (by omega)
  have b0 := e (z+a-p) (by omega)
  rw [show z+a-p+(p-a)=z by omega] at t
  rw [show p+(z+a-p)=a+z by omega] at b0
  exact t.symm.trans b0

theorem imposible (f : Primera x j i j) (e : Primera x v u v) (h : Primera x n u n)
    (a : Cerca N B i j) (c : Cerca N B u v) (z : Cerca N B u n)
    (l : i≤u) (w : j-i<v-u) (y : v<n) : False := by
  have d := (paso f e a c w).2.2
  rw [max_eq_right l] at d
  have g : Banda u u := ⟨le_rfl,by omega⟩
  have e₁ := CodexBFibonacciEnLasPrimerasParejas.cubre e g
  have h₁ := CodexBFibonacciEnLasPrimerasParejas.cubre h g
  have s := f.1
  unfold Cerca at a c z
  apply no_gira e le_rfl e₁ (by omega : 0<v-u-(j-i)) (by omega)
  apply ciclo_de_texto (doble e le_rfl e₁) (doble h le_rfl h₁) (by omega) (by omega) (by omega)
  · intro t v₁
    unfold desde
    rw [←add_assoc]
    exact d _ (by omega) (by omega)
  intro t v₁
  unfold desde
  rw [show v-u-(v-u-(j-i))=j-i by omega,←add_assoc]
  exact copia_a f (by omega) (by omega)

theorem descarta (f : Primera x j i j) (g : Primera x t r t)
    (e : Primera x v u v) (h : Primera x n k n)
    (a : Cerca N B i j) (b : Cerca N B r t) (c : Cerca N B u v) (z : Cerca N B k n)
    (l : j<t) (m : t<v) (y : v<n) : False := by
  obtain ⟨rfl,w,s⟩ := quedan f g e h a b c z l m y
  have := basico g e m
  exact imposible f e h a c z s.le (by omega) y

end CodexBElCuartoObligaAGirar
#print axioms CodexBElCuartoObligaAGirar.ciclo_de_texto
#print axioms CodexBElCuartoObligaAGirar.imposible
#print axioms CodexBElCuartoObligaAGirar.descarta
