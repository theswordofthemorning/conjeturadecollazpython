import CodexBAvocetasLeerLaColumnaYLasParidades

/- Codex B · R1250 · Avocetas. El índice (64 por cuatro a la n menos trece) dividido por tres da cinco paridades fijas. Las dos alturas consecutivas empiezan con los mismos bits bajos. -/
namespace CodexBAvocetasUnaColumnaParaDosAlturas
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
open CodexBAvocetasUnSaltoQueVuelveAlIntervalo (impares)
open CodexBAvocetasElSumandoDeLaColumna (ultimo)
open CodexBAvocetasConcatenarLasRutasDeCopias (concatena)
open CodexBAvocetasElPerfilDeTodasLasCopias (Perfil ruta)

def columna (n : ℕ) := (64*4^n-13)/3

def cinco (C x : ℕ) := 0<C ∧ 3*x+13=32*C

theorem dato (n : ℕ) : cinco (2*4^n) (columna n) := by
  have t : 4^n%3=1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ,Nat.mul_mod,ih]
  have s : 0<4^n := by positivity
  unfold cinco columna
  omega

theorem primero (h : cinco C x) : iterar 1 x=16*C-6 := by
  unfold cinco at h
  rw [ultimo,iterar,T]
  split <;> omega

theorem segundo (h : cinco C x) : iterar 2 x=8*C-3 := by
  rw [ultimo,primero h,T]
  have := h.1
  split <;> omega

theorem tercero (h : cinco C x) : iterar 3 x=12*C-4 := by
  rw [ultimo,segundo h,T]
  have := h.1
  split <;> omega

theorem cuarto (h : cinco C x) : iterar 4 x=6*C-2 := by
  rw [ultimo,tercero h,T]
  have := h.1
  split <;> omega

theorem corte (h : cinco C x) : iterar 5 x=3*C-1 := by
  rw [ultimo,cuarto h,T]
  have := h.1
  split <;> omega

theorem minimo (h : cinco C x) (l : k≤5) : 3*C-1≤ iterar k x := by
  have a := h.1
  have b := h.2
  interval_cases k
  · rw [iterar];omega
  · rw [primero h];omega
  · rw [segundo h];omega
  · rw [tercero h];omega
  · rw [cuarto h];omega
  rw [corte h]

theorem letras (h : cinco C x) : palabra 5 x=[1,0] := by
  have t := h.1
  have v := h.2
  have a : iterar 0 x%2=1 := by rw [iterar];omega
  have b : iterar 1 x%2=0 := by rw [primero h];omega
  have c : iterar 2 x%2=1 := by rw [segundo h];omega
  have d : iterar 3 x%2=0 := by rw [tercero h];omega
  have e : iterar 4 x%2=0 := by rw [cuarto h];omega
  have f : peso 2 x=1 := by rw [partes,partes,b,a,peso]
  have l : pares 2 x=1 := by rw [pares,f]
  have z : pares 0 x=0 := by simp [pares]
  simp [palabra,a,b,c,d,e,l,z]

end CodexBAvocetasUnaColumnaParaDosAlturas
#print axioms CodexBAvocetasUnaColumnaParaDosAlturas.dato
#print axioms CodexBAvocetasUnaColumnaParaDosAlturas.primero
#print axioms CodexBAvocetasUnaColumnaParaDosAlturas.segundo
#print axioms CodexBAvocetasUnaColumnaParaDosAlturas.tercero
#print axioms CodexBAvocetasUnaColumnaParaDosAlturas.cuarto
#print axioms CodexBAvocetasUnaColumnaParaDosAlturas.corte
#print axioms CodexBAvocetasUnaColumnaParaDosAlturas.minimo
#print axioms CodexBAvocetasUnaColumnaParaDosAlturas.letras
