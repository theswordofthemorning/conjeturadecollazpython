import CodexBAvocetasLaUnicidadDeCadaPalabra

/- Codex B · R1224 · Avocetas. El número de pasos pares antes del primer impar se lee en el extremo de la palabra. Su positividad detecta una copia antigua. -/
namespace CodexBAvocetasElUltimoEstadoRecuerdaLaParidad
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

def fin : ℕ → List ℕ → ℕ
| s,[] => s
| _,a::l => fin a l

theorem ceros (k i : ℕ) : palabra k i=[] ↔ peso k i=0 := by
  rw [←List.length_eq_zero_iff,longitud]

theorem anade_par (k i : ℕ) (p : 0<peso k i) (s t : ℕ) :
    fin s (palabra k i)=fin t (palabra k i) := by
  cases h : palabra k i with
  | nil =>
    have l := (ceros ..).mp h
    omega
  | cons => rfl

theorem primero (k i : ℕ) (p : 0<peso k i) (s : ℕ) :
    fin s (palabra k i)=0 ↔ i%2=1 := by
  induction k generalizing s with
  | zero => rw [peso] at p;omega
  | succ k ih =>
    rw [palabra]
    by_cases v : 0<peso k i
    · split
      · exact ih v s
      rw [fin]
      exact ih v _
    have e : peso k i=0 := by omega
    rw [partes,e] at p
    have a : iterar k i%2≠0 := by omega
    rw [ite_eq_right a,(ceros ..).mpr e,fin,fin,pares,e,Nat.sub_zero]
    cases k with
    | zero => rw [iterar] at a;omega
    | succ k =>
      rw [peso] at e
      omega

theorem ultima (f : Firma d i w y) (p : 0<w) (s : ℕ) :
    fin s (palabra d i)=0 ↔ i%2=1 :=
  primero d i (by rwa [f.cuenta]) s

end CodexBAvocetasElUltimoEstadoRecuerdaLaParidad
#print axioms CodexBAvocetasElUltimoEstadoRecuerdaLaParidad.ceros
#print axioms CodexBAvocetasElUltimoEstadoRecuerdaLaParidad.anade_par
#print axioms CodexBAvocetasElUltimoEstadoRecuerdaLaParidad.primero
#print axioms CodexBAvocetasElUltimoEstadoRecuerdaLaParidad.ultima
