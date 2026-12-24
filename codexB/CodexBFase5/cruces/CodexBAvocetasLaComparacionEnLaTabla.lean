import CodexBAvocetasLaMarcaFinitaDeCadaPregunta

/- Codex B · R1245 · Avocetas. La lectura de una casilla con el resto bajo de una copia y su desplazamiento equivale a la desigualdad de resistencia en la fecha pedida. -/
namespace CodexBAvocetasLaComparacionEnLaTabla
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
open CodexBAvocetasLosDatosFinitosDelIndice (Dato dato compara extrae)
open CodexBAvocetasElMismoJuicioSobreCadaCopia (copia)
open CodexBAvocetasElPerfilYLaTablaDecidenLaLista (clasifica)
open CodexBAvocetasElConjuntoFinitoDeDesplazamientos (Sitio mapa paso contiene agrega)
open CodexBAvocetasLaMarcaFinitaDeCadaPregunta (Marca marca perfil)
open CodexBAvocetasElConjuntoFinitoDeDesplazamientos (Distancia)
variable {α : Type} {E₀ E₁ : Finset (Sitio s)}

def resto (h : Dato s) (c : Distancia s) : ℕ :=
  (((h.2.1.val:ℤ)+c.val)%2^(3*s)).toNat

def consulta (h : Dato s) (c : Distancia s) (k : Fin (3*s+1)) : Bool :=
  let x := resto h c
  have l : k.val≤3*s := Nat.le_of_lt_succ k.isLt
  have t : Cabe s c.val := mem_Ioo.mp c.property
  h.2.2 k ⟨peso k.val x,Nat.lt_succ_of_le ((pocos k.val x).trans l)⟩
    ⟨ajuste k.val x c.val,mem_Icc.mpr (acota l t x)⟩

theorem desplaza (c : Distancia s) (e : c.val=(x:ℤ)-i) (d : ℕ) :
    resto (dato s d i) c=x%2^(3*s) := by
  simp only [resto,dato]
  rw [e,Int.natCast_mod,Int.natCast_pow]
  norm_num only [Int.cast_ofNat,Nat.cast_ofNat]
  rw [Int.emod_add_emod,show (i:ℤ)+(x-i)=x by omega]
  norm_cast

theorem exacta (c : Distancia s) (e : c.val=(x:ℤ)-i) (k : Fin (3*s+1)) (v : k.val≤d) :
    consulta (dato s d i) c k=true ↔ 2^d≤ iterar k.val (x+2^d*3) := by
  have h : x%2^(3*s)≡x [MOD 2^(3*s)] := by
    show x%2^(3*s)%2^(3*s)=x%2^(3*s)
    rw [Nat.mod_mod]
  obtain ⟨a,b⟩ := CodexBAvocetasElErrorDeLosPrimerosBits.iguales h
    (Nat.le_of_lt_succ k.isLt)
  rw [alto v e]
  simp only [consulta,dato,tabla,decide_eq_true_eq]
  change umbral k.val (peso k.val (resto (dato s d i) c))
    (ajuste k.val (resto (dato s d i) c) c.val) d i ↔ _
  rw [desplaza c e,a]
  unfold ajuste
  rw [a,b]

end CodexBAvocetasLaComparacionEnLaTabla
#print axioms CodexBAvocetasLaComparacionEnLaTabla.desplaza
#print axioms CodexBAvocetasLaComparacionEnLaTabla.exacta
