import CodexBAvocetasLaOtraPosibilidad

/- Codex B · R980 · Avocetas. Si en un resto unitario faltan las posiciones distintas a partir de su altura inicial, la respuesta es constante en toda esa progresión a la escala fijada. -/
namespace CodexBAvocetasUnaTernaEnCadaResto
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasUnaFilaConDosEscalas (h identidad seis)
open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBAvocetasLaPosicionDistinta (Punto Distinta Sale una)
open CodexBAvocetasElCambioQueSeElige (par crea interior activa sale)
open CodexBAvocetasDividirDentroDeTresPisos (giro queda resto)
open CodexBAvocetasTransportarLosTresBits (avanza alternativa)
open CodexBAvocetasLaVueltaExactaDeLaDistinta (vuelta paso suma dentro inversa caracteriza regreso)
open CodexBAvocetasUnaVueltaSinSalidas (Limpia Persiste Cambio conserva bloque rompe)
open CodexBAvocetasUnaCadenaPeriodicaForzada (posiciones reglas repite periodica altura cadena)
open CodexBAvocetasElPeriodoMinimoDeLasReglas (minimo)
open CodexBAvocetasUnaCadenaEnCadaAltura (Cadena)
open CodexBAvocetasLasDosColasPeriodicas (Periodica)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b c d r i j k l m n B D w s t : ℕ} {f g : Fila}
open CodexBAvocetasElRestoQueSobrevive (En Viva mantiene sube siguiente futuro)
open CodexBAvocetasHastaLaPrimeraSalida (Salto Repite primera compatible)
open CodexBAvocetasLaOtraPosibilidad (Escapa construye tiempos prefijos)
open CodexBTodasLasClasesEnCadaLinea (linea color cualquiera)
open CodexBAvocetasPreguntas (marca separa)
open IgualdadIdentitaria (Collatz Identicos)
def Hay (f : Fila) (c a l : ℕ) := ∃ k≥l, ∃ z, Distinta f c (3^k) z ∧ z≡a [MOD 3^l]

theorem borra (v : 0<l) (p : a%3≠0) (q : ¬Hay f c a l)
    (t : l≤k) (b : x<3^(k+1)) (r : x≡a [MOD 3^l]) :
    h f (c*x)=h f (c*(x%3^k)) := by
  let y := x%3^k
  have m : x≡y [MOD 3^k] := by unfold y Nat.ModEq;rw [Nat.mod_mod]
  have e : y≡a [MOD 3^l] := (m.symm.of_dvd (pow_dvd_pow 3 t)).trans r
  have d : 3∣3^k := dvd_pow_self _ (by omega)
  have z : y%3≠0 := by
    rw [show y%3=a%3 from e.of_dvd (dvd_pow_self 3 (by omega))]
    exact p
  have u : y<3^k := Nat.mod_lt _ (by positivity)
  have l₁ : ¬(h f (c*y)≠h f (c*(y+3^k)) ∨ h f (c*(y+3^k))≠h f (c*(y+2*3^k))) := by
    intro s
    obtain ⟨w,h,r⟩ := una d u z s
    exact q ⟨k,t,w,h,(r.of_dvd (pow_dvd_pow _ t)).trans e⟩
  push Not at l₁
  rw [pow_succ'] at b
  change h f (c*x)=h f (c*y)
  rcases CodexBAvocetasLaPosicionDistinta.tres u b m with g|g|g
  · exact congrArg (fun i=>h f (c*i)) g
  · exact (congrArg (fun i=>h f (c*i)) g).trans l₁.1.symm
  exact (congrArg (fun i=>h f (c*i)) g).trans (l₁.1.trans l₁.2).symm

theorem constante (v : 0<l) (p : a%3≠0) (q : ¬Hay f c a l)
    (r : x≡a [MOD 3^l]) : h f (c*x)=h f (c*(a%3^l)) := by
  suffices h : ∀ k≥l, ∀ x<3^k, x≡a [MOD 3^l] → h f (c*x)=h f (c*(a%3^l)) by
    have b := Nat.lt_pow_self (by decide : 1<3) (n:=x+l)
    exact h (x+l) (by omega) _ (by omega) r
  intro k t
  induction k, t using Nat.le_induction with
  | base =>
    intro y b s
    have d : y%3^l=a%3^l := s
    rw [←d,Nat.mod_eq_of_lt b]
  | succ k t ih =>
    intro x b m
    rw [borra v p q t b m]
    exact ih _ (Nat.mod_lt _ (by positivity))
      (((show x%3^k≡x [MOD 3^k] by unfold Nat.ModEq;rw [Nat.mod_mod]).of_dvd
        (pow_dvd_pow _ t)).trans m)

end CodexBAvocetasUnaTernaEnCadaResto
#print axioms CodexBAvocetasUnaTernaEnCadaResto.borra
#print axioms CodexBAvocetasUnaTernaEnCadaResto.constante
