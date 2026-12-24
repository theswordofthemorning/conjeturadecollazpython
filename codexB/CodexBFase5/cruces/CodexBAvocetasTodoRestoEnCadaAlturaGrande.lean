import CodexBAvocetasArbitrariamenteAltasEnCadaResto

/- Codex B · R982 · Avocetas. Los fallos necesarios ocupan simultáneamente todos los prefijos unitarios de una longitud fijada en cada altura suficientemente grande. Dentro de cada prefijo hay repetición o escape. -/
namespace CodexBAvocetasTodoRestoEnCadaAlturaGrande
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
open CodexBAvocetasUnaTernaEnCadaResto (Hay constante)
open CodexBAvocetasArbitrariamenteAltasEnCadaResto (hay altas)
theorem nace (g : ¬Collatz) (b : a%3≠0) (l H : ℕ) :
    ∃ k≥H, ∃ z, En (marca 1) a l 0 k z := by
  obtain ⟨k,u,z,t,h⟩ := altas g (by decide : 0<1) b (H+l) l
  exact ⟨k,by omega,z,by omega,by rw [pow_zero];exact t,by rw [pow_zero,one_mul];exact h⟩

theorem dicotomia (g : ¬Collatz) (b : a%3≠0) (l H : ℕ) :
    Repite (marca 1) a l ∨ ∃ k≥H, ∃ S Z, S 0=0 ∧ Escapa (marca 1) a l k S Z := by
  by_cases p : Repite (marca 1) a l
  · exact .inl p
  obtain ⟨k,v,z,h⟩ := nace g b l H
  obtain ⟨S,Z,i,_,q⟩ := construye h p
  exact .inr ⟨k,v,S,Z,i,q⟩

theorem simultaneas (g : ¬Collatz) (l M : ℕ) :
    ∃ H, ∀ w≥H, ∀ a<M, a%3≠0 → Viva (marca 1) a l w := by
  induction M with
  | zero => exact ⟨0,fun _ _ _ h=>by omega⟩
  | succ M ih =>
    obtain ⟨H,t⟩ := ih
    by_cases v : M%3=0
    · exact ⟨H,fun w r a h b=>t w r a (by omega) b⟩
    obtain ⟨k,d,z,p⟩ := nace g v l H
    refine ⟨k,?_⟩
    intro w l₁ a h b
    by_cases e : a=M
    · subst a
      exact futuro (CodexBAvocetasPreguntas.conserva 1) ⟨0,k,z,by omega,p⟩ l₁
    exact t w (by omega) a (by omega) b

end CodexBAvocetasTodoRestoEnCadaAlturaGrande
#print axioms CodexBAvocetasTodoRestoEnCadaAlturaGrande.nace
#print axioms CodexBAvocetasTodoRestoEnCadaAlturaGrande.dicotomia
#print axioms CodexBAvocetasTodoRestoEnCadaAlturaGrande.simultaneas
