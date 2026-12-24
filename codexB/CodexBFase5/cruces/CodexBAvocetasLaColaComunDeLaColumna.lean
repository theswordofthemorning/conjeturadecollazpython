import CodexBAvocetasUnaColumnaParaDosAlturas

/- Codex B · R1251 · Avocetas. Después de cinco pasos vienen sólo impares hasta el corte. Las dos firmas se leen en forma cerrada. -/
namespace CodexBAvocetasLaColaComunDeLaColumna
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

def familia (h : ℕ) := replicate h 3 ++ [1,0]

theorem largo (h : ℕ) : (familia h).length=h+2 := by simp [familia]

theorem valor_final (g : cinco C x) (p : 0<b) (u : 3*C=2^h*b) :
    iterar (5+h) x=3^h*b-1 := by
  rw [sumar,corte g,u,impares p]

theorem cola (g : cinco C x) (p : 0<b) (u : 3*C=2^h*b) :
    palabra (5+h) x=familia h := by
  induction h generalizing b with
  | zero => exact letras g
  | succ h ih =>
    rw [pow_succ,mul_assoc] at u
    have e := ih (by positivity) u
    have f := longitud (5+h) x
    rw [e,largo] at f
    have y : pares (5+h) x=3 := by unfold pares;omega
    have t : iterar (5+h) x%2=1 := by
      rw [valor_final g (by positivity) u,mul_left_comm _ 2]
      have s : 0<3^h*b := by positivity
      omega
    rw [←add_assoc,palabra,t,ite_eq_right (by decide : (1:ℕ)≠0),y,e]
    rw [familia,familia,List.replicate_succ,List.cons_append]

theorem firma_columna (g : cinco C x) (p : 0<b) (u : 3*C=2^h*b) (v : x<2^(5+h)) :
    Firma (5+h) x (h+2) (3^h*b-1) := by
  have f := longitud (5+h) x
  rw [cola g p u,largo] at f
  exact ⟨v,f.symm,valor_final g p u⟩

theorem escala (n : ℕ) : 2^(2*n)=4^n := by rw [pow_mul];rfl

theorem impar_n (n : ℕ) :
    Firma (5+2*n) (columna n) (2*n+2) (3^(2*n)*6-1) := by
  have h := dato n
  have a := h.2
  exact firma_columna h (by decide) (by rw [escala];ring)
    (by rw [pow_add,escala];omega)

theorem par_n (n : ℕ) :
    Firma (5+(2*n+1)) (columna n) (2*n+1+2) (3^(2*n+1)*3-1) := by
  have h := dato n
  have a := h.2
  exact firma_columna h (by decide) (by rw [pow_succ,escala];ring)
    (by rw [pow_add,pow_succ 2 (2*n),escala];omega)

end CodexBAvocetasLaColaComunDeLaColumna
#print axioms CodexBAvocetasLaColaComunDeLaColumna.largo
#print axioms CodexBAvocetasLaColaComunDeLaColumna.valor_final
#print axioms CodexBAvocetasLaColaComunDeLaColumna.cola
#print axioms CodexBAvocetasLaColaComunDeLaColumna.firma_columna
#print axioms CodexBAvocetasLaColaComunDeLaColumna.escala
#print axioms CodexBAvocetasLaColaComunDeLaColumna.impar_n
#print axioms CodexBAvocetasLaColaComunDeLaColumna.par_n
