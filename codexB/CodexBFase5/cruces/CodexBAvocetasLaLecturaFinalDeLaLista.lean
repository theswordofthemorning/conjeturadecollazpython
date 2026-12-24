import CodexBAvocetasLaComparacionEnLaTabla

/- Codex B · R1246 · Avocetas. Se comprueba que ningún estado final corresponde a un índice par y que cada copia pasa las comparaciones necesarias. -/
namespace CodexBAvocetasLaLecturaFinalDeLaLista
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

def aprueba (h : Dato s) (E : Finset (Sitio s)) : Bool :=
  decide (∀x∈E, x.1.val=0 ∧ ∀k : Fin (3*s+1), k.val≤h.1.val → consulta h x.2 k=true)

theorem sitio (f : Firma d i w y) (a : d-w=s)
    (v : (E₀ : Set (Sitio s))=mapa s (palabra d i)) (t : Sitio s) (u : t∈E₀) :
    Perfil d i w y t.1.val t.2.val := by
  rw [perfil f a]
  exact ⟨t,by rw [←v];exact u,rfl,rfl⟩

theorem final (f : Firma d i w y) (a : d-w=s) (p : 0<w)
    (v : (E₀ : Set (Sitio s))=mapa s (palabra d i)) :
    aprueba (dato s d i) E₀=true ↔ Dificil d w y := by
  rw [aprueba,decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨p,(inicio f p).mpr ?_,fun j g=>?_⟩
    · intro q c r
      obtain ⟨x,m,e,_⟩ := (perfil f a).mp r
      rw [←v] at m
      exact e.symm.trans (h x m).1
    have r : Perfil d i w y (fin (d-w) (palabra d j)) ((j:ℤ)-i) :=
      ⟨j,g,rfl,rfl⟩
    obtain ⟨x,m,_,e⟩ := (perfil f a).mp r
    rw [←v] at m
    have t : pares d j≤s := by rw [pares,g.cuenta,a]
    apply (resiste t).mpr
    intro k l b
    let k' : Fin (3*s+1) := ⟨k,by omega⟩
    exact (exacta x.2 e k' l).mp ((h x m).2 k' (le_min l b))
  rintro ⟨_,n,b⟩ x m
  have t := sitio f a v x m
  refine ⟨(inicio f p).mp n _ _ t,?_⟩
  obtain ⟨j,g,_,e⟩ := t
  intro k l
  have r : k.val≤d := l.trans (min_le_left d (3*s))
  exact (exacta x.2 e k r).mpr (b j g _ r)

end CodexBAvocetasLaLecturaFinalDeLaLista
#print axioms CodexBAvocetasLaLecturaFinalDeLaLista.sitio
#print axioms CodexBAvocetasLaLecturaFinalDeLaLista.final
