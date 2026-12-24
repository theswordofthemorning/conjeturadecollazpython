import CodexBAvocetasElUltimoEstadoRecuerdaLaParidad

/- Codex B · R1225 · Avocetas. A cada letra se permite elegir una letra menor o igual que la anterior para la segunda palabra. Quedan registrados el desplazamiento y la paridad. -/
namespace CodexBAvocetasBuscarTodasLasPalabrasDeLaFirma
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

def Ruta : List ℕ → ℕ → ℤ → ℕ → ℤ → Prop
| [],p,c,q,z => p=q ∧ c=z
| a::l,p,c,q,z => ∃b≤p, ∃u : ℤ, 3*u=cambio a b c ∧ Ruta l b u q z

theorem lectura_ruta :
    Ruta l₁ p c₀ q c₁ ↔ ∃r, orden p r ∧ fin p r=q ∧ lee l₁ r c₀=some c₁ := by
  induction l₁ generalizing p c₀ with
  | nil =>
    rw [Ruta]
    constructor
    · exact fun h=>⟨[],by simp [orden,fin,lee,h.1,h.2]⟩
    rintro ⟨_|⟨a,l⟩,_,t,u⟩
    · exact ⟨t,by simpa [lee] using u⟩
    simp [lee] at u
  | cons a l ih =>
    rw [Ruta]
    constructor
    · rintro ⟨b,v,u,g,r⟩
      obtain ⟨s,h,w,e⟩ := ih.mp r
      exact ⟨b::s,⟨v,h⟩,w,(parcial ..).mpr ⟨u,g,e⟩⟩
    rintro ⟨_|⟨b,r⟩,h,w,e⟩
    · simp [lee] at e
    obtain ⟨u,g,y⟩ := (parcial ..).mp e
    rw [orden] at h
    exact ⟨b,h.1,u,g,ih.mpr ⟨r,h.2,w,y⟩⟩

theorem misma_longitud (l : lee l₁ l₂ c₀=some c₁) : l₁.length=l₂.length := by
  induction l₁ generalizing l₂ c₀ with
  | nil => cases l₂ <;> simp_all [lee]
  | cons a t ih =>
    cases l₂ with
    | nil => simp [lee] at l
    | cons b r =>
      obtain ⟨c,_,h⟩ := (parcial ..).mp l
      simp only [List.length_cons,ih h]

theorem fin_menor (l : Ruta l₁ p c₀ q c₁) : q≤p := by
  induction l₁ generalizing p c₀ with
  | nil => exact le_of_eq l.1.symm
  | cons a t ih =>
    obtain ⟨b,v,_,_,h⟩ := l
    exact (ih h).trans v

theorem limita (g : orden s l₁) (v : p≤s) (h : Cabe s c₀) (l : Ruta l₁ p c₀ q c₁) :
    Cabe s c₁ := by
  obtain ⟨r,u,_,e⟩ := lectura_ruta.mp l
  exact acotado g (reduce u v) h e

end CodexBAvocetasBuscarTodasLasPalabrasDeLaFirma
#print axioms CodexBAvocetasBuscarTodasLasPalabrasDeLaFirma.lectura_ruta
#print axioms CodexBAvocetasBuscarTodasLasPalabrasDeLaFirma.misma_longitud
#print axioms CodexBAvocetasBuscarTodasLasPalabrasDeLaFirma.fin_menor
#print axioms CodexBAvocetasBuscarTodasLasPalabrasDeLaFirma.limita
