import CodexBAvocetasLaLecturaFinalDeLaLista

/- Codex B · R1247 · Avocetas. El conjunto de copias se actualiza con una letra mediante operaciones finitas, sin buscar un índice del tablero. -/
namespace CodexBAvocetasLaActualizacionDeLosEstados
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
open CodexBAvocetasLaComparacionEnLaTabla (consulta exacta)
open CodexBAvocetasLaLecturaFinalDeLaLista (aprueba final)

def vacia (s : ℕ) : Finset (Sitio s) :=
  {(⟨s,by omega⟩,⟨0,mem_Ioo.mpr (inicial s)⟩)}

def mueve (a : ℕ) (E : Finset (Sitio s)) : Finset (Sitio s) :=
  univ.filter fun y=>∃x∈E, y.1.val≤x.1.val ∧ 3*y.2.val=cambio a y.1.val x.2.val

theorem inicial_mapa (s : ℕ) : (vacia s : Set (Sitio s))=mapa s [] := by
  apply Set.ext
  intro x
  change x∈vacia s ↔ Ruta [] s 0 x.1.val x.2.val
  rw [vacia,mem_singleton,Ruta]
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  rintro ⟨h,e⟩
  exact Prod.ext (Fin.ext h.symm) (Subtype.ext e.symm)

theorem actualiza (a : ℕ) (E : Finset (Sitio s)) :
    (mueve a E : Set (Sitio s))=paso a (E : Set (Sitio s)) := by
  apply Set.ext
  intro x
  simp only [mueve,mem_coe,mem_filter,mem_univ,true_and,paso,Set.mem_ofPred_eq]

theorem pega (l : orden s l₁) (g : (E₀ : Set (Sitio s))=mapa s l₁) (a : ℕ) :
    (mueve a E₀ : Set (Sitio s))=mapa s (l₁++[a]) := by
  rw [actualiza,g,agrega l]

end CodexBAvocetasLaActualizacionDeLosEstados
#print axioms CodexBAvocetasLaActualizacionDeLosEstados.inicial_mapa
#print axioms CodexBAvocetasLaActualizacionDeLosEstados.actualiza
#print axioms CodexBAvocetasLaActualizacionDeLosEstados.pega
