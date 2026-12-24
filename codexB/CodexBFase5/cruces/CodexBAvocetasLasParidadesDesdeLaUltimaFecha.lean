import CodexBAvocetasLaActualizacionDeLosEstados

/- Codex B · R1248 · Avocetas. A partir de las paridades leídas al revés se obtiene la lista de letras sin almacenar la altura. -/
namespace CodexBAvocetasLasParidadesDesdeLaUltimaFecha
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

def signos : ℕ → ℕ → List ℕ
| 0,_ => []
| d+1,i => (iterar d i%2)::signos d i

def escribe : ℕ → List ℕ → List ℕ
| _,[] => []
| p,b::r => if b=0 then escribe (p-1) r else p::escribe p r

theorem recupera (d i : ℕ) : escribe (pares d i) (signos d i)=palabra d i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have v := pocos d i
    rw [signos,escribe,palabra]
    split
    next l =>
      have t : pares (d+1) i-1=pares d i := by unfold pares;rw [partes];omega
      simpa only [l,ite_true,t] using ih
    next l =>
      have t : pares (d+1) i=pares d i := by unfold pares;rw [partes];omega
      rw [t,ih]

theorem delante (g : orden s (l₁++l₂)) : orden s l₁ := by
  induction l₁ generalizing s with
  | nil => trivial
  | cons a l ih =>
    rw [List.cons_append,orden] at g
    exact ⟨g.1,ih g.2⟩

def lee_signos : ℕ → Finset (Sitio s) → List ℕ → Finset (Sitio s)
| _,E,[] => E
| p,E,b::r => if b=0 then lee_signos (p-1) E r else lee_signos p (mueve p E) r

theorem recorre (g : (E₀ : Set (Sitio s))=mapa s l₁) (v : orden s (l₁++escribe p l₂)) :
    (lee_signos p E₀ l₂ : Set (Sitio s))=mapa s (l₁++escribe p l₂) := by
  induction l₂ generalizing l₁ p E₀ with
  | nil => simpa only [escribe,lee_signos,List.append_nil] using g
  | cons a r ih =>
    rw [escribe] at v
    rw [lee_signos,escribe]
    split
    next b =>
      rw [ite_eq_left b] at v
      exact ih g v
    next b =>
      rw [ite_eq_right b] at v
      have l := delante v
      rw [show l₁++p::escribe p r=l₁++[p]++escribe p r by simp] at v ⊢
      exact ih (CodexBAvocetasLaActualizacionDeLosEstados.pega l g p) v

end CodexBAvocetasLasParidadesDesdeLaUltimaFecha
#print axioms CodexBAvocetasLasParidadesDesdeLaUltimaFecha.recupera
#print axioms CodexBAvocetasLasParidadesDesdeLaUltimaFecha.delante
#print axioms CodexBAvocetasLasParidadesDesdeLaUltimaFecha.recorre
