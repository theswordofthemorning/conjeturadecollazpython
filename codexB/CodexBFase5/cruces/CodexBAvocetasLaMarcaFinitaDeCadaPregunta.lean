import CodexBAvocetasElConjuntoFinitoDeDesplazamientos

/- Codex B · R1244 · Avocetas. Para s fijo, la pertenencia a la lista de preguntas es constante en cada marca finita obtenida leyendo la columna y sus paridades. -/
namespace CodexBAvocetasLaMarcaFinitaDeCadaPregunta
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

abbrev Marca (s : ℕ) := Dato s × Set (Sitio s)

def marca (s d i : ℕ) : Marca s := (dato s d i,mapa s (palabra d i))

theorem finito (s : ℕ) : Finite (Marca s) := by infer_instance

theorem perfil (f : Firma d i w z) (a : d-w=s) :
    Perfil d i w z q c₀ ↔
      ∃x∈mapa s (palabra d i), x.1.val=q ∧ x.2.val=c₀ := by
  have v := ordenada d i
  rw [pares,f.cuenta,a] at v
  rw [ruta f,a,contiene v]

theorem veredicto (f : Firma d i w z) (g : Firma e j u t)
    (a : d-w=s) (b : e-u=s) (p : 0<w) (v : 0<u)
    (h : marca s d i=marca s e j) :
    Dificil d w z ↔ Dificil e u t := by
  refine clasifica f g a b (congrArg Prod.fst h) ?_ p v
  have l : mapa s (palabra d i)=mapa s (palabra e j) := congrArg Prod.snd h
  funext q c
  apply propext
  rw [perfil f a,perfil g b,l]

def pregunta (m : Marca s) := ∃d i w y, 0<w ∧ d-w=s ∧ Firma d i w y ∧
    marca s d i=m ∧ Dificil d w y

theorem decide_marca (f : Firma d i w z) (a : d-w=s) (p : 0<w) :
    pregunta (marca s d i) ↔ Dificil d w z := by
  constructor
  · rintro ⟨e,j,u,t,v,b,g,h,l⟩
    exact (veredicto g f b a v p h).mp l
  exact fun l=>⟨d,i,w,z,p,a,f,rfl,l⟩

end CodexBAvocetasLaMarcaFinitaDeCadaPregunta
#print axioms CodexBAvocetasLaMarcaFinitaDeCadaPregunta.finito
#print axioms CodexBAvocetasLaMarcaFinitaDeCadaPregunta.perfil
#print axioms CodexBAvocetasLaMarcaFinitaDeCadaPregunta.veredicto
#print axioms CodexBAvocetasLaMarcaFinitaDeCadaPregunta.decide_marca
