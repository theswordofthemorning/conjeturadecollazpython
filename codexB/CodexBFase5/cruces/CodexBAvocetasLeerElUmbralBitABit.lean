import CodexBAvocetasUnConjuntoFinitoDeUmbrales

/- Codex B · R1239 · Avocetas. Una tabla finita de comparaciones lineales se actualiza con cada nuevo bit alto a bajo mediante división entera por dos. -/
namespace CodexBAvocetasLeerElUmbralBitABit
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
open CodexBAvocetasUnConjuntoFinitoDeUmbrales (limiteS umbral ajuste alto acota)

def retrocede (w b : ℕ) (c : ℤ) := (3^w*(b:ℤ)+c)/2

theorem paso (k w d i b : ℕ) (c : ℤ) :
    umbral k w c (d+1) (2*i+b) ↔ umbral k w (retrocede w b c) d i := by
  unfold umbral retrocede
  push_cast
  rw [pow_succ,
    show (2:ℤ)^k*(2^d*2)=2*(2^k*2^d) by ring,
    show (3:ℤ)^w*(2*i+b+2^d*2*3)+c=
      2*(3^w*(i+2^d*3))+(3^w*b+c) by ring]
  omega

theorem posible (h : w≤3*s) (v : b≤1) (a : -limiteS s≤c₀) (l : c₀≤limiteS s) :
    -limiteS s≤retrocede w b c₀ ∧ retrocede w b c₀≤limiteS s := by
  have p : (3:ℤ)^w≤3^(3*s) := pow_le_pow_right₀ (by decide) h
  have t : (3:ℤ)^(3*s)≤limiteS s := by
    unfold limiteS
    have f : (0:ℤ)<2^s := by positivity
    exact le_mul_of_one_le_left (by positivity) (by omega)
  have y : (0:ℤ)≤3^w := by positivity
  unfold retrocede
  interval_cases b <;> norm_num <;> omega

abbrev Limite (s : ℕ) := ↥(Icc (-limiteS s) (limiteS s))

abbrev Tabla (s : ℕ) := Fin (3*s+1) → Fin (3*s+1) → Limite s → Bool

def tabla (s d i : ℕ) : Tabla s :=
  fun k w c=>decide ((2:ℤ)^k.val*2^d≤3^w.val*((i:ℤ)+2^d*3)+c.val)

def anterior (w : Fin (3*s+1)) (b : ℕ) (v : b≤1) (c : Limite s) : Limite s :=
  ⟨retrocede w b c,mem_Icc.mpr (posible (Nat.le_of_lt_succ w.isLt) v
    (mem_Icc.mp c.property).1 (mem_Icc.mp c.property).2)⟩

def avanza (b : ℕ) (v : b≤1) (t : Tabla s) : Tabla s :=
  fun k w c=>t k w (anterior w b v c)

theorem lectura_tabla (b : ℕ) (v : b≤1) (s d i : ℕ) :
    tabla s (d+1) (2*i+b)=avanza b v (tabla s d i) := by
  funext k w c
  apply Bool.eq_iff_iff.mpr
  simp only [avanza,tabla,decide_eq_true_eq]
  exact paso _ _ _ _ _ _

end CodexBAvocetasLeerElUmbralBitABit
#print axioms CodexBAvocetasLeerElUmbralBitABit.paso
#print axioms CodexBAvocetasLeerElUmbralBitABit.posible
#print axioms CodexBAvocetasLeerElUmbralBitABit.lectura_tabla
