import CodexBAvocetasLasTresVecesDelNumeroDePares

/- Codex B · R1236 · Avocetas. Para la decisión exacta basta el perfil y las primeras 3s comparaciones en los desplazamientos de valor absoluto inferior a 2^s. -/
namespace CodexBAvocetasBastaMirarLasCopiasCercanas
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

def Local (s d i : ℕ) (R : ℕ → ℤ → Prop) :=
    (∀q c, R q c → q=0) ∧
    ∀q c, Cabe s c → R q c → Corta s d ((i+c).toNat)

theorem limitado (f : Firma d i w y) (t : d-w=s) (r : Perfil d i w y q c₀) :
    Cabe s c₀ := by
  have l := ordenada d i
  rw [pares,f.cuenta,t] at l
  have h := (ruta f _ _).mp r
  rw [t] at h
  exact limita l le_rfl (inicial s) h

theorem criterio (f : Firma d i w y) (p : 0<w) (t : d-w=s) :
    Dificil d w y ↔ Local s d i (Perfil d i w y) := by
  constructor
  · rintro ⟨_,n,v⟩
    refine ⟨(inicio f p).mp n,?_⟩
    rintro q c _ ⟨j,g,_,e⟩
    rw [show ((i:ℤ)+c).toNat=j by omega]
    exact fun k l _=>v j g k l
  rintro ⟨a,b⟩
  refine ⟨p,(inicio f p).mpr a,fun j g=>?_⟩
  have l : pares d j≤s := by rw [pares,g.cuenta,t]
  have h : Perfil d i w y (fin (d-w) (palabra d j)) ((j:ℤ)-i) := ⟨j,g,rfl,rfl⟩
  have e := b _ _ (limitado f t h) h
  rw [show ((i:ℤ)+(j-i)).toNat=j by omega] at e
  exact (resiste l).mpr e

theorem representante (f : Firma d i w y) (p : 0<w) (t : d-w=s) :
    ∃u, 0<u ∧ u≤(s+1)^3 ∧ ∃j z, Firma (s+u) j u z ∧
    (Dificil d w y ↔ Local s d i (Perfil (s+u) j u z)) := by
  obtain ⟨u,a,b,j,z,g,h⟩ := representa f p t
  exact ⟨u,a,b,j,z,g,by rw [criterio f p t,h]⟩

end CodexBAvocetasBastaMirarLasCopiasCercanas
#print axioms CodexBAvocetasBastaMirarLasCopiasCercanas.limitado
#print axioms CodexBAvocetasBastaMirarLasCopiasCercanas.criterio
#print axioms CodexBAvocetasBastaMirarLasCopiasCercanas.representante
