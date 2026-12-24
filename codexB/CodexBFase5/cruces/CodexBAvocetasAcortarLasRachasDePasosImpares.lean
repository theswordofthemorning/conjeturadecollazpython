import CodexBAvocetasUnaRachaObligaAlBucle

/- Codex B · R1230 · Avocetas. Una racha suficientemente larga permite quitar una letra o agregar las que se desee conservando los dos estados de sus extremos. -/
namespace CodexBAvocetasAcortarLasRachasDePasosImpares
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

theorem cambia (u : a≤s) (v : p≤s) (b : Cabe s c₀)
    (g : (p+1)*(s+1)≤n) (l : n≤m+1) (r : Ruta (replicate n a) p c₀ q c₁) :
    Ruta (replicate m a) p c₀ q c₁ := by
  induction p using Nat.strong_induction_on generalizing n m c₀ with
  | h p ih =>
    rw [Nat.succ_mul] at g
    have w := r
    rw [show n=(s+1)+(n-(s+1)) by omega] at w
    obtain ⟨x,c,y,z⟩ := separa.mp w
    have f := fin_menor y
    rcases Nat.eq_or_lt_of_le f with e|e
    · subst x
      rw [show m=(m-(n-(s+1)))+(n-(s+1)) by omega]
      exact separa.mpr ⟨p,c,elige_largo u v b y _,z⟩
    have i : (x+1)*(s+1)≤p*(s+1) := Nat.mul_le_mul_right (s+1) e
    have j := Nat.le_mul_of_pos_left (s+1) (by omega : 0<x+1)
    have t := limita (orden_repite u _) v b y
    rw [show m=(s+1)+(m-(s+1)) by omega]
    exact separa.mpr ⟨x,c,y,ih x e (n:=n-(s+1)) (by omega) t (by omega) (by omega) z⟩

def tope (s : ℕ) := (s+1)*(s+1)

theorem reduce_ruta (u : a≤s) (v : p≤s) (b : Cabe s c₀)
    (g : tope s≤n) :
    Ruta (replicate n a) p c₀ q c₁ ↔ Ruta (replicate (tope s) a) p c₀ q c₁ := by
  have t : (p+1)*(s+1)≤tope s := Nat.mul_le_mul_right _ (by omega : p+1≤s+1)
  induction n,g using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    exact ⟨fun l=>ih.mp (cambia u v b (t.trans (by omega)) le_rfl l),
      fun l=>cambia u v b t (by omega) l⟩

theorem conserva (u : a≤s) (v : p≤s) (b : Cabe s c₀) :
    Ruta (replicate n a) p c₀ q c₁ ↔
    Ruta (replicate (min n (tope s)) a) p c₀ q c₁ := by
  rcases le_total n (tope s) with l|l
  · rw [min_eq_left l]
  rw [min_eq_right l]
  exact reduce_ruta u v b l

end CodexBAvocetasAcortarLasRachasDePasosImpares
#print axioms CodexBAvocetasAcortarLasRachasDePasosImpares.cambia
#print axioms CodexBAvocetasAcortarLasRachasDePasosImpares.reduce_ruta
#print axioms CodexBAvocetasAcortarLasRachasDePasosImpares.conserva
