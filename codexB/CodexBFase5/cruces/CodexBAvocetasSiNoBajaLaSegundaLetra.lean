import CodexBAvocetasConcatenarLasRutasDeCopias

/- Codex B · R1228 · Avocetas. En una racha con las dos letras fijas, restar la diferencia de las potencias de dos transforma cada paso en una multiplicación por dos tercios. -/
namespace CodexBAvocetasSiNoBajaLaSegundaLetra
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite partes impar)
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste pesado fuerte)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista primera_impar testigo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLaVentanaDeLasCopias (valor)
open CodexBAvocetasElNumeroDeCopiasQuePermanecen (copias)
variable {l₁ l₂ l₃ : List ℕ} {c₀ c₁ c₂ c₃ : ℤ}
open CodexBAvocetasLeerLosImparesEnOrdenInverso (pares orden palabra suma reduce longitud ordenada constante formula)
open CodexBAvocetasUnCambioDeEstadoPorImpar (lee cambio balance quita lectura)
open CodexBAvocetasLaDivisibilidadDeLaDiferencia (comparar)
open CodexBAvocetasLasCotasDelComparador (Cabe inicial cabe acotado entre parcial)
open CodexBAvocetasLaFirmaDelSufijo (Paso elige sube)
open CodexBAvocetasTodaPalabraOrdenadaSeRealiza (Realiza existe)
open CodexBAvocetasLaDivisibilidadDeLaDiferencia (retira)
open CodexBAvocetasLaUnicidadDeCadaPalabra (firma original misma unica una prueba)
open CodexBAvocetasElUltimoEstadoRecuerdaLaParidad (fin ultima)
open CodexBAvocetasBuscarTodasLasPalabrasDeLaFirma (Ruta lectura_ruta misma_longitud fin_menor limita)
open CodexBAvocetasLasCopiasEnElEstadoFinal (estados localiza nueva)
open List (replicate)
open CodexBAvocetasConcatenarLasRutasDeCopias (concatena separa orden_repite)

def fijo (a p : ℕ) : ℤ := 2^a-2^p

theorem punto (a p : ℕ) : 3*fijo a p=cambio a p (fijo a p) := by
  unfold cambio fijo
  ring

theorem bucle (a p n : ℕ) : Ruta (replicate n a) p (fijo a p) p (fijo a p) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ,Ruta]
    exact ⟨p,le_rfl,_,punto a p,ih⟩

theorem diferencia (h : Ruta (replicate n a) p c₀ p c₁) :
    (2:ℤ)^n*(c₀-fijo a p)=3^n*(c₁-fijo a p) := by
  induction n generalizing c₀ with
  | zero =>
    have b : c₀=c₁ := h.2
    simp [b]
  | succ n ih =>
    rw [List.replicate_succ,Ruta] at h
    obtain ⟨b,v,c,e,t⟩ := h
    have y := fin_menor t
    rw [show b=p by omega] at e t
    have f : 2*(c₀-fijo a p)=3*(c-fijo a p) := by
      unfold fijo
      unfold cambio at e
      omega
    rw [pow_succ,pow_succ,mul_assoc,f,←mul_assoc,mul_comm ((2:ℤ)^n) 3,
      mul_assoc,ih t]
    ring

theorem entra (u : a≤s) (v : p≤s) : Cabe s (fijo a p) := by
  have x : (2:ℤ)^a≤2^s := pow_le_pow_right₀ (by decide) u
  have y : (2:ℤ)^p≤2^s := pow_le_pow_right₀ (by decide) v
  have b : (0:ℤ)<2^a := by positivity
  have l : (0:ℤ)<2^p := by positivity
  unfold Cabe fijo
  omega

end CodexBAvocetasSiNoBajaLaSegundaLetra
#print axioms CodexBAvocetasSiNoBajaLaSegundaLetra.punto
#print axioms CodexBAvocetasSiNoBajaLaSegundaLetra.bucle
#print axioms CodexBAvocetasSiNoBajaLaSegundaLetra.diferencia
#print axioms CodexBAvocetasSiNoBajaLaSegundaLetra.entra
