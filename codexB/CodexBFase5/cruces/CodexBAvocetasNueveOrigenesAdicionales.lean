import CodexBAvocetasLaCuartaEnSetenta

/- Codex B · R808 · Avocetas. La misma llegada X certifica nueve orígenes distintos, de pesos cero a cuatro. Ninguno es heredado de una ventana más corta. -/
namespace CodexBAvocetasNueveOrigenesAdicionales
open Salidas (iterar T)
open Reinicios (peso)
open CodexBAvocetasFilaDeUves (N V)
open CodexBAvocetasElPesoDeLasDosParejas (ancho)
open CodexBAvocetasVentanaSobreLaFila (Destino)
open CodexBAvocetasLosTresOrigenes (Origen Tres)
open CodexBAvocetasLaClasificacionYUnaCuarta (Empareja Cuarta)
open CodexBAvocetasLaCuartaEnSetenta (X)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

open CodexBAvocetasUnSoloEmparejamientoLocal (Dos Par fila)
open CodexBAvocetasCertificado (lectura)
open CodexBAvocetasLaPruebaFinitaPorVentana (examen exacto)

def Nueve (K w : ℕ) := (w≤3 ∧ K+2*w=71) ∨ (w≤4 ∧ K+2*w=74)

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem impares : ∀ w<4, Origen (71-2*w) w X := by
  simp only [Origen,Destino,Dos,Par,←lectura]
  decide +kernel

theorem pares : ∀ w<5, Origen (74-2*w) w X := by
  simp only [Origen,Destino,Dos,Par,←lectura]
  decide +kernel

variable {K w : ℕ}

theorem rango (h : Nueve K w) : 65≤K ∧ K≤74 ∧ w≤4 := by
  unfold Nueve at h
  omega

theorem disponible (h : Nueve K w) : Origen K w X := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · rw [show K=71-2*w by omega]
    exact impares w (by omega)
  rw [show K=74-2*w by omega]
  exact pares w (by omega)

theorem adicional (h : Nueve K w) : ¬Tres K w X := by
  have a := rango h
  unfold Tres
  omega

theorem refuta (h : Nueve K w) : examen K=false := by
  exact Bool.eq_false_iff.mpr (fun e=>adicional h ((exacto ..).mp e _ _ (disponible h)))

theorem sesenta_y_cinco : examen 65=false := refuta (w:=3) (by left;decide)

end CodexBAvocetasNueveOrigenesAdicionales
#print axioms CodexBAvocetasNueveOrigenesAdicionales.impares
#print axioms CodexBAvocetasNueveOrigenesAdicionales.pares
#print axioms CodexBAvocetasNueveOrigenesAdicionales.rango
#print axioms CodexBAvocetasNueveOrigenesAdicionales.disponible
#print axioms CodexBAvocetasNueveOrigenesAdicionales.adicional
#print axioms CodexBAvocetasNueveOrigenesAdicionales.refuta
#print axioms CodexBAvocetasNueveOrigenesAdicionales.sesenta_y_cinco
