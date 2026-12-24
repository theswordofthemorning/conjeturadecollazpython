import CodexBAvocetasElErrorDeLosPrimerosBits

/- Codex B · R1238 · Avocetas. Una comparación lineal entera en el índice y el tamaño decide la bajada de una copia. El término independiente pertenece a un intervalo que sólo depende de s. -/
namespace CodexBAvocetasUnConjuntoFinitoDeUmbrales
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
open CodexBAvocetasLasTresVecesDelNumeroDePares (Corta resiste)
open CodexBAvocetasBastaMirarLasCopiasCercanas (Local limitado criterio)
open CodexBAvocetasElErrorDeLosPrimerosBits (diferencia traslada comienzo)

def limiteS (s : ℕ) : ℤ := (2^s+1)*3^(3*s)

def umbral (k w : ℕ) (c : ℤ) (d i : ℕ) :=
    (2:ℤ)^k*2^d≤3^w*((i:ℤ)+2^d*3)+c

def ajuste (k x : ℕ) (c : ℤ) : ℤ := 3^peso k x*c+extra k x

theorem alto (v : k≤d) (e : c₀=(x:ℤ)-i) :
    2^d≤ iterar k (x+2^d*3) ↔ umbral k (peso k x) (ajuste k x c₀) d i := by
  have h := identidad k (x+2^d*3)
  have f := comienzo d x v
  rw [f.1,f.2] at h
  have z : (2:ℤ)^k*iterar k (x+2^d*3)=
      3^peso k x*((x:ℤ)+2^d*3)+extra k x := by exact_mod_cast h
  unfold umbral ajuste
  rw [e,show (3:ℤ)^peso k x*((i:ℤ)+2^d*3)+(3^peso k x*((x:ℤ)-i)+extra k x)=
      3^peso k x*((x:ℤ)+2^d*3)+extra k x by ring,←z]
  rw [mul_le_mul_iff_right₀ (by positivity : (0:ℤ)<2^k)]
  norm_cast

theorem acota (v : k≤3*s) (l : Cabe s c₀) (x : ℕ) :
    -limiteS s≤ajuste k x c₀ ∧ ajuste k x c₀≤limiteS s := by
  have h : (3:ℤ)^peso k x≤3^(3*s) :=
    pow_le_pow_right₀ (by decide) ((pocos k x).trans v)
  have z : (extra k x:ℤ)≤3^(3*s) := by
    have b : extra k x≤3^k := (Nat.le_add_right _ _).trans (diferencia k x)
    exact_mod_cast b.trans (Nat.pow_le_pow_right (by decide : 0<3) v)
  have p : (0:ℤ)≤3^peso k x := by positivity
  have t := mul_le_mul_of_nonneg_right h (by positivity : (0:ℤ)≤2^s)
  have a := mul_le_mul_of_nonneg_left l.1.le p
  have b := mul_le_mul_of_nonneg_left l.2.le p
  rw [mul_neg] at a
  unfold ajuste limiteS
  rw [mul_comm ((2:ℤ)^s+1),mul_add,mul_one]
  omega

end CodexBAvocetasUnConjuntoFinitoDeUmbrales
#print axioms CodexBAvocetasUnConjuntoFinitoDeUmbrales.alto
#print axioms CodexBAvocetasUnConjuntoFinitoDeUmbrales.acota
