import CodexBAvocetasLaColaComunDeLaColumna

/- Codex B · R1252 · Avocetas. La letra tres puede repetirse arbitrariamente. Después de las letras uno y cero sólo queda el desplazamiento cero, con índice impar. -/
namespace CodexBAvocetasElUnicoIndiceDeLaFamilia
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
open CodexBAvocetasUnaColumnaParaDosAlturas (columna cinco dato corte minimo letras)
open CodexBAvocetasLaColaComunDeLaColumna (familia largo valor_final cola firma_columna escala impar_n par_n)

def Uno (p : ℕ) (c : ℤ) := (p=3 ∧ c=0) ∨ (p=1 ∧ c=2)

theorem tres (a : Uno p c₀) (b : q≤p) (u : 3*c₁=cambio 3 q c₀) :
    Uno q c₁ := by
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    interval_cases q <;> norm_num [Uno,cambio] at * <;> omega

theorem dos (a : Uno p c₀) (h : Ruta [1,0] p c₀ q c₁) : q=0 ∧ c₁=0 := by
  simp only [Ruta] at h
  obtain ⟨x,v,r,u,y,w,t,f,rfl,rfl⟩ := h
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> interval_cases x <;>
    interval_cases y <;> norm_num [cambio] at * <;> omega

theorem paso (a : Uno p c₀) (g : Ruta (familia h) p c₀ q c₁) : q=0 ∧ c₁=0 := by
  induction h generalizing p c₀ with
  | zero => exact dos a g
  | succ h ih =>
    have l : familia (h+1)=3::familia h := by
      rw [familia,familia,List.replicate_succ,List.cons_append]
    rw [l,Ruta] at g
    obtain ⟨b,v,u,f,t⟩ := g
    exact ih (tres a v f) t

theorem unica_copia (f : Firma (5+h) i (h+2) y)
    (a : palabra (5+h) i=familia h) (g : Firma (5+h) j (h+2) y) : i=j := by
  have v := (localiza f (c₁:=(j:ℤ)-i)).mpr ⟨j,g,rfl⟩
  obtain ⟨q,r⟩ := v
  rw [a,show 5+h-(h+2)=3 by omega] at r
  have u := (paso (Or.inl ⟨rfl,rfl⟩) r).2
  omega

theorem nueva_firma (f : Firma (5+h) i (h+2) y)
    (a : palabra (5+h) i=familia h) : Nueva (5+h) (h+2) y := by
  apply (nueva f (by omega)).mpr
  intro q c r
  rw [a,show 5+h-(h+2)=3 by omega] at r
  exact (paso (Or.inl ⟨rfl,rfl⟩) r).1

end CodexBAvocetasElUnicoIndiceDeLaFamilia
#print axioms CodexBAvocetasElUnicoIndiceDeLaFamilia.tres
#print axioms CodexBAvocetasElUnicoIndiceDeLaFamilia.dos
#print axioms CodexBAvocetasElUnicoIndiceDeLaFamilia.paso
#print axioms CodexBAvocetasElUnicoIndiceDeLaFamilia.unica_copia
#print axioms CodexBAvocetasElUnicoIndiceDeLaFamilia.nueva_firma
