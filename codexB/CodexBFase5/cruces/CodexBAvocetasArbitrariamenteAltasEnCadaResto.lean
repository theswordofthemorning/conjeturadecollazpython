import CodexBAvocetasUnaTernaEnCadaResto

/- Codex B · R981 · Avocetas. Un fallo de Collatz daría ternas de marca no constante de denominadores arbitrariamente grandes, en cada progresión unitaria y para cualquier escala positiva ya fijada. -/
namespace CodexBAvocetasArbitrariamenteAltasEnCadaResto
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
theorem proyecta (u : Respeta f) (v : 0<c) (b : 0<a) (p : 0<x) (l : ℕ) :
    ∃ y, y≡a [MOD 3^l] ∧ h f (c*y)=f x := by
  obtain ⟨n,_,d⟩ := cualquiera p (by positivity : 0<6*c*3^l) (6*c*a-1) 0
  unfold color linea at d
  refine ⟨a+3^l*n,Nat.add_mul_mod_self_left _ _ _,?_⟩
  unfold h
  have z : 0<6*c*a := by positivity
  rw [show 6*(c*(a+3^l*n))-1=6*c*a-1+6*c*3^l*n by
    rw [show 6*(c*(a+3^l*n))=6*c*a+6*c*3^l*n by ring];omega]
  exact (u d).symm

theorem hay (g : ¬Collatz) (v : 0<c) (b : a%3≠0) (q : 0<l) :
    Hay (marca 1) c a l := by
  obtain ⟨x,p,y,r,d⟩ := separa g (by decide : 0<1)
  obtain ⟨j,e,t⟩ := proyecta (CodexBAvocetasPreguntas.conserva 1) v (by omega : 0<a) p l
  obtain ⟨i,h,s⟩ := proyecta (CodexBAvocetasPreguntas.conserva 1) v (by omega : 0<a) r l
  by_contra m
  exact d (t.symm.trans ((constante q b m e).trans ((constante q b m h).symm.trans s)))

theorem altas (g : ¬Collatz) (v : 0<c) (b : a%3≠0) (H l : ℕ) :
    ∃ k≥H, ∃ z, Distinta (marca 1) c (3^k) z ∧ z≡a [MOD 3^l] := by
  obtain ⟨k,t,z,p,h⟩ := hay g v b (by omega : 0<H+l+1)
  exact ⟨k,by omega,z,p,h.of_dvd (pow_dvd_pow _ (by omega))⟩

end CodexBAvocetasArbitrariamenteAltasEnCadaResto
#print axioms CodexBAvocetasArbitrariamenteAltasEnCadaResto.proyecta
#print axioms CodexBAvocetasArbitrariamenteAltasEnCadaResto.hay
#print axioms CodexBAvocetasArbitrariamenteAltasEnCadaResto.altas
