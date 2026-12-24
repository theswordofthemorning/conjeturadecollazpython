import CodexBAvocetasLaPruebaFinitaPorVentana

/- Codex B · R788 · Avocetas. Todo destino unidad de la ventana tiene un representante real de profundidad a lo sumo 9K+50. También lo tiene por encima de cualquier altura prefijada. -/
namespace CodexBAvocetasDeUnOrigenALaFila
open Salidas (iterar T)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasCopias (puntas)
open CodexBAvocetasCuatroEnProgresion (Cuatro)
open CodexBAvocetasUnSoloEmparejamientoLocal (Par Dos fila)
open CodexBAvocetasElRelojMasTemprano (avanza Temprana paso)
open CodexBAvocetasElPesoDeLasDosParejas (ancho limite cambia siguiente)
open CodexBAvocetasVentanaSobreLaFila (Destino)
open CodexBAvocetasCertificado (toca lectura)
open CodexBAvocetasFilaDeUves (V)
open CodexBAvocetasCuatroPorImpar (positivo)
open CodexBAvocetasSeisFechasSinImpares (fase instala)
open CodexBTrazo (Trazo)
open Reinicios (peso)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

theorem fases : ∀ y<9, y%3≠0 → ∃ k<6, (2^k*y)%9=8 := by decide +kernel

variable {y K w : ℕ}

theorem cero (l : y%3≠0) (H : ℕ) :
    ∃ j, H≤j ∧ j≤6*H+11 ∧ ∃ i, 0 < i ∧ Trazo (j+1) 0 (V i) y := by
  have h : (y%9)%3≠0 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 3∣9)]
  obtain ⟨k,r,t⟩ := fases _ (Nat.mod_lt _ (by decide)) h
  refine ⟨6*H+k+5,by omega,by omega,instala ?_ (by omega)⟩
  rw [fase,show (6*H+k+5+1)%6=k by omega]
  rwa [Nat.mul_mod_mod] at t

theorem instala_destino (z : Destino K w y) (H : ℕ) :
    ∃ j, H≤j ∧ j+K≤6*H+9*K+50 ∧ ∃ i, 0 < i ∧ i<2^(j+K) ∧ Trazo (j+1) w (V i) y := by
  obtain ⟨u,b,d,t⟩ := z
  have v := limite b d t
  have e : ∃ j, H≤j ∧ j+K≤6*H+9*K+50 ∧ ∃ i, 0 < i ∧ Trazo (j+1) w (V i) y := by
    rcases Nat.eq_zero_or_pos w with rfl|h
    · obtain ⟨j,g,q,p⟩ := cero u H
      exact ⟨j,g,by omega,p⟩
    exact ⟨H+4*w+14,by omega,by omega,positivo u h (by omega)⟩
  obtain ⟨j,r,g,i,m,s⟩ := e
  refine ⟨j,r,g,i,m,?_,s⟩
  rw [CodexBAvocetasVentanaSobreLaFila.rango,
    ←(CodexBAvocetasVentanaSobreLaFila.posicion ..).1,
    ←(CodexBAvocetasVentanaSobreLaFila.posicion ..).2,s.1,s.2]
  exact d

end CodexBAvocetasDeUnOrigenALaFila
#print axioms CodexBAvocetasDeUnOrigenALaFila.fases
#print axioms CodexBAvocetasDeUnOrigenALaFila.cero
#print axioms CodexBAvocetasDeUnOrigenALaFila.instala_destino
