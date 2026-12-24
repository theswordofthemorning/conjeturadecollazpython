import CodexBAvocetasLasCopiasEnElEstadoFinal

/- Codex B · R1227 · Avocetas. Para separar un tramo se conserva el último número de pares permitido y la diferencia entera acumulada en la unión. -/
namespace CodexBAvocetasConcatenarLasRutasDeCopias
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

theorem concatena :
    Ruta (l₁++l₂) p c₀ q c₁ ↔ ∃b c, Ruta l₁ p c₀ b c ∧ Ruta l₂ b c q c₁ := by
  induction l₁ generalizing p c₀ with
  | nil =>
    simp only [List.nil_append,Ruta]
    constructor
    · exact fun h=>⟨p,c₀,⟨rfl,rfl⟩,h⟩
    rintro ⟨b,c,⟨rfl,rfl⟩,h⟩
    exact h
  | cons a l ih =>
    rw [List.cons_append,Ruta]
    constructor
    · rintro ⟨t,v,u,g,l⟩
      obtain ⟨b,c,x,y⟩ := ih.mp l
      exact ⟨b,c,⟨t,v,u,g,x⟩,y⟩
    rintro ⟨b,c,⟨t,v,u,g,x⟩,y⟩
    exact ⟨t,v,u,g,ih.mpr ⟨b,c,x,y⟩⟩

theorem separa :
    Ruta (replicate (m+n) a) p c₀ q c₁ ↔
      ∃b c, Ruta (replicate m a) p c₀ b c ∧ Ruta (replicate n a) b c q c₁ := by
  rw [List.replicate_add,concatena]

theorem orden_repite (v : a≤s) (n : ℕ) : orden s (replicate n a) := by
  induction n generalizing s with
  | zero => simp [orden]
  | succ n ih =>
    rw [List.replicate_succ,orden]
    exact ⟨v,ih le_rfl⟩

end CodexBAvocetasConcatenarLasRutasDeCopias
#print axioms CodexBAvocetasConcatenarLasRutasDeCopias.concatena
#print axioms CodexBAvocetasConcatenarLasRutasDeCopias.separa
#print axioms CodexBAvocetasConcatenarLasRutasDeCopias.orden_repite
