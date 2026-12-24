import CodexBAvocetasElRecorteSimultaneoDeLasRachas

/- Codex B · R1233 · Avocetas. El perfil de una columna contiene cada desplazamiento con signo hasta una copia y cuántos pares preceden al primer impar de esa copia. -/
namespace CodexBAvocetasElPerfilDeTodasLasCopias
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

def Perfil (d i w y : ℕ) (q : ℕ) (c : ℤ) :=
  ∃j, Firma d j w y ∧ fin (d-w) (palabra d j)=q ∧ c=(j:ℤ)-i

theorem ruta (f : Firma d i w y) (q : ℕ) (c : ℤ) :
    Perfil d i w y q c ↔ Ruta (palabra d i) (d-w) 0 q c := (estados f).symm

theorem lugares (d i w y : ℕ) (c : ℤ) :
    (∃q, Perfil d i w y q c) ↔ ∃j, Firma d j w y ∧ c=(j:ℤ)-i := by
  constructor
  · rintro ⟨q,j,f,_,g⟩
    exact ⟨j,f,g⟩
  rintro ⟨j,f,t⟩
  exact ⟨_,j,f,rfl,t⟩

theorem inicio (f : Firma d i w y) (p : 0<w) :
    Nueva d w y ↔ ∀q c, Perfil d i w y q c → q=0 := by
  simp only [ruta f]
  exact nueva f p

theorem ambos (f : Firma d i w y) (g : Firma h j u z) (p : 0<w) (v : 0<u)
    (t : Perfil d i w y=Perfil h j u z) : Nueva d w y ↔ Nueva h u z := by
  rw [inicio f p,inicio g v,t]

theorem impares (f : Firma d i w y) (p : 0<w) :
    i%2=1 ↔ Perfil d i w y 0 0 := by
  constructor
  · exact fun a=>⟨i,f,(ultima f p _).mpr a,by simp⟩
  rintro ⟨j,g,t,e⟩
  rw [show i=j by omega]
  exact (ultima g p _).mp t

end CodexBAvocetasElPerfilDeTodasLasCopias
#print axioms CodexBAvocetasElPerfilDeTodasLasCopias.ruta
#print axioms CodexBAvocetasElPerfilDeTodasLasCopias.lugares
#print axioms CodexBAvocetasElPerfilDeTodasLasCopias.inicio
#print axioms CodexBAvocetasElPerfilDeTodasLasCopias.ambos
#print axioms CodexBAvocetasElPerfilDeTodasLasCopias.impares
