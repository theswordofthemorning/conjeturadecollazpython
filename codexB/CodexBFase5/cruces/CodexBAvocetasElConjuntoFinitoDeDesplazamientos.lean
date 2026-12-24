import CodexBAvocetasElPerfilYLaTablaDecidenLaLista

/- Codex B · R1243 · Avocetas. Las rutas se guardan mediante un subconjunto de un conjunto finito. Al agregar una letra sólo hace falta actualizar ese subconjunto. -/
namespace CodexBAvocetasElConjuntoFinitoDeDesplazamientos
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

abbrev Distancia (s : ℕ) := ↥(Ioo (-(2:ℤ)^s) (2^s))

abbrev Sitio (s : ℕ) := Fin (s+1) × Distancia s

def mapa (s : ℕ) (l : List ℕ) : Set (Sitio s) :=
    {x | Ruta l s 0 x.1.val x.2.val}

def paso (a : ℕ) (E : Set (Sitio s)) : Set (Sitio s) :=
    {y | ∃x∈E, y.1.val≤x.1.val ∧ 3*y.2.val=cambio a y.1.val x.2.val}

theorem sitios (s : ℕ) : Finite (Set (Sitio s)) := by infer_instance

theorem ultimo (a : ℕ) :
    Ruta [a] p c₀ q c₁ ↔ q≤p ∧ 3*c₁=cambio a q c₀ := by
  rw [Ruta]
  constructor
  · rintro ⟨b,h,c,r,t⟩
    rw [Ruta] at t
    exact ⟨t.1 ▸ h,by rw [←t.1,←t.2,r]⟩
  exact fun t=>⟨q,t.1,c₁,t.2,⟨rfl,rfl⟩⟩

theorem agrega (h : orden s l₁) (a : ℕ) :
    mapa s (l₁++[a])=paso a (mapa s l₁) := by
  apply Set.ext
  rintro ⟨q,c⟩
  change Ruta (l₁++[a]) s 0 q.val c.val ↔
    ∃x∈mapa s l₁, q.val≤x.1.val ∧ 3*c.val=cambio a q.val x.2.val
  rw [concatena]
  constructor
  · rintro ⟨p,b,t,v⟩
    have e := fin_menor t
    have u := limita h le_rfl (inicial s) t
    exact ⟨(⟨p,by omega⟩,⟨b,mem_Ioo.mpr u⟩),t,(ultimo _).mp v⟩
  rintro ⟨x,t,y⟩
  exact ⟨x.1,x.2,t,(ultimo _).mpr y⟩

theorem contiene (l : orden s l₁) :
    Ruta l₁ s 0 q c₀ ↔ ∃x∈mapa s l₁, x.1.val=q ∧ x.2.val=c₀ := by
  constructor
  · intro t
    have e := fin_menor t
    have u := limita l le_rfl (inicial s) t
    exact ⟨(⟨q,by omega⟩,⟨c₀,mem_Ioo.mpr u⟩),t,rfl,rfl⟩
  rintro ⟨x,t,rfl,rfl⟩
  exact t

end CodexBAvocetasElConjuntoFinitoDeDesplazamientos
#print axioms CodexBAvocetasElConjuntoFinitoDeDesplazamientos.sitios
#print axioms CodexBAvocetasElConjuntoFinitoDeDesplazamientos.ultimo
#print axioms CodexBAvocetasElConjuntoFinitoDeDesplazamientos.agrega
#print axioms CodexBAvocetasElConjuntoFinitoDeDesplazamientos.contiene
