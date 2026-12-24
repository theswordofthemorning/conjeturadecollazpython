import CodexBAvocetasNoSeOcultaAlAmpliar

/- Codex B · R790 · Avocetas. Para los relojes completos, las tres familias se leen en V. Dos son potencias de dos. La tercera llega a 152 con dos impares en d menos uno pasos. -/
namespace CodexBAvocetasLasTresFormasEnLaV
open Salidas (iterar T)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasCopias (puntas)
open CodexBAvocetasCuatroEnProgresion (Cuatro)
open CodexBAvocetasUnSoloEmparejamientoLocal (Par Dos fila)
open CodexBAvocetasElRelojMasTemprano (avanza Temprana paso)
open CodexBAvocetasElPesoDeLasDosParejas (ancho limite cambia siguiente)
open CodexBAvocetasVentanaSobreLaFila (Destino)
open CodexBAvocetasCertificado (toca lectura)
open CodexBAvocetasLosTresOrigenes (Tres)
open CodexBAvocetasLaPreguntaPorUnCuartoOrigen (Reconoce)
open CodexBAvocetasFilaDeUves (V)
open CodexBAvocetasCuatroPorImpar (ceros)
open CodexBUnImparNoBasta (pares)
open CodexBTrazo (Trazo)
open Reinicios (peso)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def Formas (d i : ℕ) := V i=2^(d+1) ∨ V i=2^(d+2) ∨
  (1≤d ∧ Trazo (d-1) 2 (V i) 152)

theorem lee (K w x : ℕ) : Reconoce K w x ↔
    ∃ t≤K, Tres (K-t) (w+peso t x) (iterar t x) := by
  induction K generalizing w x with
  | zero => simp [Reconoce,peso,iterar]
  | succ K ih =>
    rw [Reconoce,ih]
    constructor
    · rintro (h|⟨t,l,u⟩)
      · exact ⟨0,by omega,by simpa only [tsub_zero,peso,add_zero,iterar]⟩
      exact ⟨t+1,by omega,by rw [Nat.add_sub_add_right,peso,iterar,←add_assoc];exact u⟩
    rintro ⟨_|t,l,u⟩
    · left
      simpa only [tsub_zero,peso,add_zero,iterar] using u
    rw [Nat.add_sub_add_right,peso,iterar,←add_assoc] at u
    exact Or.inr ⟨t,by omega,u⟩

theorem lectura (d i : ℕ) : Reconoce (d+1) 0 (V i) ↔ Formas d i := by
  rw [lee,Formas]
  constructor
  · rintro ⟨t,l,h⟩
    rw [zero_add] at h
    rcases h with ⟨a,b,e⟩|⟨a,b,e⟩|⟨a,b,e⟩
    · left
      have f := pares b
      rwa [e,mul_one,show t=d+1 by omega] at f
    · right
      left
      have f := pares b
      rw [e,show t=d by omega] at f
      rw [pow_add]
      exact f
    exact Or.inr (Or.inr ⟨by omega,by rw [show d-1=t by omega];exact ⟨e,b⟩⟩)
  rintro (e|e|⟨l,h⟩)
  · obtain ⟨z,b⟩ := ceros (d+1) 1
    rw [mul_one,←e] at z b
    exact ⟨d+1,le_rfl,Or.inl ⟨by omega,by omega,z⟩⟩
  · rw [pow_add] at e
    obtain ⟨z,b⟩ := ceros d (2^2)
    rw [←e] at z b
    exact ⟨d,by omega,Or.inr (Or.inl ⟨by omega,by omega,z⟩)⟩
  exact ⟨d-1,by omega,Or.inr (Or.inr ⟨by omega,by rw [zero_add,h.2],h.1⟩)⟩

end CodexBAvocetasLasTresFormasEnLaV
#print axioms CodexBAvocetasLasTresFormasEnLaV.lee
#print axioms CodexBAvocetasLasTresFormasEnLaV.lectura
