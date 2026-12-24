import CodexBAvocetasSiNoBajaLaSegundaLetra

/- Codex B · R1229 · Avocetas. Si las dos letras permanecen constantes durante s+1 impares, la ruta ya está en el punto fijo y se puede repetir cualquier número de veces. -/
namespace CodexBAvocetasUnaRachaObligaAlBucle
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
open CodexBAvocetasSiNoBajaLaSegundaLetra (fijo punto bucle diferencia entra)

theorem corto (u : Cabe s c₀) (v : Cabe s c₁) (g : c₀-c₁=(3:ℤ)^(s+1)*c₂) :
    c₀=c₁ := by
  have b : (2:ℤ)^(s+1)≤3^(s+1) := pow_le_pow_left₀ (by decide) (by decide) _
  rw [pow_succ 2] at b
  unfold Cabe at u v
  rcases lt_trichotomy c₂ 0 with h|h|h
  · have t := mul_le_mul_of_nonneg_left (by omega : c₂≤(-1:ℤ))
      (by positivity : (0:ℤ)≤3^(s+1))
    rw [mul_neg_one] at t
    omega
  · rw [h,mul_zero] at g
    omega
  have t := mul_le_mul_of_nonneg_left (by omega : (1:ℤ)≤c₂)
    (by positivity : (0:ℤ)≤3^(s+1))
  rw [mul_one] at t
  omega

theorem estatico (u : a≤s) (v : p≤s) (b : Cabe s c₀)
    (h : Ruta (replicate (s+1) a) p c₀ p c₁) :
    c₀=fijo a p ∧ c₁=fijo a p := by
  have r := diferencia h
  obtain ⟨t,l⟩ := retira r
  have e := corto b (entra u v) l
  rw [e,sub_self,mul_zero] at r
  have q := (mul_eq_zero.mp r.symm).resolve_left (by positivity)
  exact ⟨e,sub_eq_zero.mp q⟩

theorem elige_largo (u : a≤s) (v : p≤s) (b : Cabe s c₀)
    (h : Ruta (replicate (s+1) a) p c₀ p c₁) (n : ℕ) :
    Ruta (replicate n a) p c₀ p c₁ := by
  obtain ⟨rfl,rfl⟩ := estatico u v b h
  exact bucle a p n

end CodexBAvocetasUnaRachaObligaAlBucle
#print axioms CodexBAvocetasUnaRachaObligaAlBucle.corto
#print axioms CodexBAvocetasUnaRachaObligaAlBucle.estatico
#print axioms CodexBAvocetasUnaRachaObligaAlBucle.elige_largo
