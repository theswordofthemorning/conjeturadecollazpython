import CodexBAvocetasLeerElUmbralBitABit

/- Codex B · R1240 · Avocetas. Un estado finito lee la columna en binario de izquierda a derecha. Conserva la altura truncada, el residuo y todas las comparaciones acotadas. -/
namespace CodexBAvocetasLosDatosFinitosDelIndice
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
open CodexBAvocetasLeerElUmbralBitABit (Limite Tabla tabla avanza lectura_tabla)

abbrev Dato (s : ℕ) := Fin (3*s+1) × Fin (2^(3*s)) × Tabla s

def dato (s d i : ℕ) : Dato s :=
  (⟨min d (3*s),by omega⟩,⟨i%2^(3*s),Nat.mod_lt _ (by positivity)⟩,tabla s d i)

def paso (b : ℕ) (v : b≤1) (x : Dato s) : Dato s :=
  (⟨min (x.1.val+1) (3*s),by omega⟩,
   ⟨(2*x.2.1.val+b)%2^(3*s),Nat.mod_lt _ (by positivity)⟩,avanza b v x.2.2)

theorem finitos (s : ℕ) : Finite (Dato s) := by infer_instance

theorem sigue (b : ℕ) (v : b≤1) (s d i : ℕ) :
    dato s (d+1) (2*i+b)=paso b v (dato s d i) := by
  apply Prod.ext
  · apply Fin.ext
    simp only [dato,paso]
    omega
  apply Prod.ext
  · apply Fin.ext
    simp only [dato,paso]
    have h : i≡i%2^(3*s) [MOD 2^(3*s)] := by
      show i%2^(3*s)=i%2^(3*s)%2^(3*s)
      rw [Nat.mod_mod]
    exact (h.mul_left 2).add_right b
  exact lectura_tabla _ v s d i

theorem compara (u : k≤3*s) (v : w≤3*s) (b : -limiteS s≤c₀ ∧ c₀≤limiteS s)
    (h : tabla s d i=tabla s e j) :
    umbral k w c₀ d i ↔ umbral k w c₀ e j := by
  let k' : Fin (3*s+1) := ⟨k,by omega⟩
  let w' : Fin (3*s+1) := ⟨w,by omega⟩
  let c' : Limite s := ⟨c₀,mem_Icc.mpr b⟩
  have v := Bool.eq_iff_iff.mp (congrFun (congrFun (congrFun h k') w') c')
  simp only [tabla,decide_eq_true_eq] at v
  exact v

theorem extrae (h : dato s d i=dato s e j) :
    min d (3*s)=min e (3*s) ∧ i≡j [MOD 2^(3*s)] ∧ tabla s d i=tabla s e j := by
  exact ⟨congrArg (fun x=>x.1.val) h,(show i%2^(3*s)=j%2^(3*s) from congrArg (fun x : Dato s=>x.2.1.val) h),
    congrArg (fun x=>x.2.2) h⟩

end CodexBAvocetasLosDatosFinitosDelIndice
#print axioms CodexBAvocetasLosDatosFinitosDelIndice.finitos
#print axioms CodexBAvocetasLosDatosFinitosDelIndice.sigue
#print axioms CodexBAvocetasLosDatosFinitosDelIndice.compara
#print axioms CodexBAvocetasLosDatosFinitosDelIndice.extrae
