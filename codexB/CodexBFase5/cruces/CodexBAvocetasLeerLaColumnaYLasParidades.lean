import CodexBAvocetasLasParidadesDesdeLaUltimaFecha

/- Codex B · R1249 · Avocetas. Para s fijo, una lectura de los bits de la columna y otra de las paridades en orden inverso deciden si su firma se añade a la lista. No se requiere una tabla de pisos anteriores. -/
namespace CodexBAvocetasLeerLaColumnaYLasParidades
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
open CodexBAvocetasLaActualizacionDeLosEstados (vacia mueve inicial_mapa)
open CodexBAvocetasLasParidadesDesdeLaUltimaFecha (signos escribe lee_signos recupera recorre)

def binaria (s : ℕ) : ℕ → ℕ → Dato s
| 0,_ => dato s 0 0
| d+1,i => CodexBAvocetasLosDatosFinitosDelIndice.paso (i%2) (by omega)
    (binaria s d (i/2))

def revisa (s d i : ℕ) (l : List ℕ) :=
  aprueba (binaria s d i) (lee_signos s (vacia s) l)

theorem por_bits (s : ℕ) (v : i<2^d) : binaria s d i=dato s d i := by
  induction d generalizing i with
  | zero =>
    rw [pow_zero] at v
    rw [binaria,show i=0 by omega]
  | succ d ih =>
    rw [pow_succ] at v
    rw [binaria,ih (by omega),←CodexBAvocetasLosDatosFinitosDelIndice.sigue,
      Nat.div_add_mod]

theorem por_signos (a : pares d i=s) :
    (lee_signos s (vacia s) (signos d i) : Set (Sitio s))=mapa s (palabra d i) := by
  have h : orden s ([]++escribe s (signos d i)) := by
    rw [List.nil_append,←a,recupera]
    exact ordenada d i
  have v := recorre (inicial_mapa s) h
  rw [List.nil_append,←a,recupera] at v
  subst s
  exact v

theorem lectura_final (f : Firma d i w y) (a : d-w=s) (p : 0<w) :
    revisa s d i (signos d i)=true ↔ Dificil d w y := by
  have t : pares d i=s := by rw [pares,f.cuenta,a]
  rw [revisa,por_bits s f.bajo]
  exact final f a p (por_signos t)

theorem finito (s : ℕ) : Finite (Dato s × Fin (s+1) × Finset (Sitio s)) := by
  infer_instance

end CodexBAvocetasLeerLaColumnaYLasParidades
#print axioms CodexBAvocetasLeerLaColumnaYLasParidades.por_bits
#print axioms CodexBAvocetasLeerLaColumnaYLasParidades.por_signos
#print axioms CodexBAvocetasLeerLaColumnaYLasParidades.lectura_final
#print axioms CodexBAvocetasLeerLaColumnaYLasParidades.finito
