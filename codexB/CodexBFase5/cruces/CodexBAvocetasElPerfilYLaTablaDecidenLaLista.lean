import CodexBAvocetasElMismoJuicioSobreCadaCopia

/- Codex B · R1242 · Avocetas. Al coincidir perfil y tabla binaria, dos columnas con igual número de pares pertenecen simultáneamente a la lista de sus respectivas alturas. -/
namespace CodexBAvocetasElPerfilYLaTablaDecidenLaLista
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

theorem transfiere (f : Firma d i w z)
    (a : d-w=s) (b : e-u=s) (h : dato s d i=dato s e j)
    (m : Perfil d i w z=Perfil e j u t)
    (r : ∀x, Firma d x w z → Resiste d x) : ∀y, Firma e y u t → Resiste e y := by
  intro y l
  have v := (lugares e j u t ((y:ℤ)-j)).mpr ⟨y,l,rfl⟩
  rw [←m,lugares] at v
  obtain ⟨x,p,o⟩ := v
  exact (copia f a b h p l o.symm).mp (r x p)

theorem clasifica (f : Firma d i w z) (g : Firma e j u t)
    (a : d-w=s) (b : e-u=s) (h : dato s d i=dato s e j)
    (m : Perfil d i w z=Perfil e j u t) (p : 0<w) (v : 0<u) :
    Dificil d w z ↔ Dificil e u t := by
  exact ⟨fun l=>⟨v,(ambos f g p v m).mp l.2.1,transfiere f a b h m l.2.2⟩,
    fun l=>⟨p,(ambos f g p v m).mpr l.2.1,transfiere g b a h.symm m.symm l.2.2⟩⟩

end CodexBAvocetasElPerfilYLaTablaDecidenLaLista
#print axioms CodexBAvocetasElPerfilYLaTablaDecidenLaLista.transfiere
#print axioms CodexBAvocetasElPerfilYLaTablaDecidenLaLista.clasifica
