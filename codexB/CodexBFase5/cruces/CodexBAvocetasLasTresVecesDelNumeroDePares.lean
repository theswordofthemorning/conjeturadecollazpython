import CodexBAvocetasUnRepresentanteDeAlturaAcotada

/- Codex B · R1235 · Avocetas. En una columna con s pasos pares sólo las primeras 3s fechas pueden ser necesarias para decidir si resiste, sin importar la altura. -/
namespace CodexBAvocetasLasTresVecesDelNumeroDePares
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
open CodexBAvocetasUnaRachaObligaAlBucle (estatico elige_largo)
open CodexBAvocetasAcortarLasRachasDePasosImpares (tope conserva)
variable {F₀ F₁ : ℕ → ℕ}
open CodexBAvocetasLasRachasDeUnaPalabra (arma presenta correcta)
open CodexBAvocetasElRecorteSimultaneoDeLasRachas (trunca rutas corta)
open CodexBAvocetasElPerfilDeTodasLasCopias (Perfil ruta lugares inicio ambos impares)
open CodexBAvocetasUnRepresentanteDeAlturaAcotada (representa)

def Corta (s d i : ℕ) := ∀k, k≤d → k≤3*s → 2^d≤ iterar k (i+2^d*3)

theorem creciente (k i : ℕ) : pares k i≤pares (k+1) i := by
  unfold pares
  rw [partes]
  omega

theorem hasta (i : ℕ) (v : k≤d) : pares k i≤pares d i := by
  induction d,v using Nat.le_induction with
  | base => exact le_rfl
  | succ d v ih => exact ih.trans (creciente d i)

theorem dominio (a : k-w≤s) (l : 3*s≤k) : 2^k≤3^w := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
  calc
    _ = (2^3)^s*2^t := by rw [←pow_mul,pow_add]
    _ ≤ (3^2)^s*3^t := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
      (Nat.pow_le_pow_left (by decide) _)
    _ = 3^(2*s+t) := by rw [←pow_mul,pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem arriba (h : pares d i≤s) (v : k≤d) (l : 3*s≤k) :
    2^d*3≤ iterar k (i+2^d*3) := by
  have e := dominio ((hasta i v).trans h) l
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le v
  rw [pow_add,mul_assoc,(alzar ..).1]
  exact (Nat.mul_le_mul_right _ e).trans (Nat.le_add_left _ _)

theorem resiste (h : pares d i≤s) : Resiste d i ↔ Corta s d i := by
  constructor
  · exact fun f k l _=>f k l
  intro g k l
  rcases le_total k (3*s) with v|v
  · exact g k l v
  have a := arriba h l v
  omega

end CodexBAvocetasLasTresVecesDelNumeroDePares
#print axioms CodexBAvocetasLasTresVecesDelNumeroDePares.creciente
#print axioms CodexBAvocetasLasTresVecesDelNumeroDePares.hasta
#print axioms CodexBAvocetasLasTresVecesDelNumeroDePares.dominio
#print axioms CodexBAvocetasLasTresVecesDelNumeroDePares.arriba
#print axioms CodexBAvocetasLasTresVecesDelNumeroDePares.resiste
