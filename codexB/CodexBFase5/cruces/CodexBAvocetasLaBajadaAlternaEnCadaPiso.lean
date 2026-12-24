import CodexBAvocetasElUnicoIndiceDeLaFamilia

/- Codex B · R1253 · Avocetas. La firma es siempre nueva. Una altura sí y otra no pasa además la prueba de resistencia, con el mismo índice de la pareja de alturas. -/
namespace CodexBAvocetasLaBajadaAlternaEnCadaPiso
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
open CodexBAvocetasElUnicoIndiceDeLaFamilia (unica_copia nueva_firma)

theorem final_mayor (b : 0<m) (u : t≤h) :
    2^h*m-1≤ iterar t (2^h*m-1) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [pow_add,mul_assoc,impares (by positivity : 0<2^a*m)]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)) _

theorem resiste (n : ℕ) : Resiste (5+2*n) (columna n) := by
  have v := (dato n).2
  have g : cinco (11*4^n) (columna n+2^(5+2*n)*3) := by
    rw [pow_add,escala]
    unfold cinco
    have : 0<4^n := by positivity
    omega
  intro k l
  have f : 2^(5+2*n)≤3*(11*4^n)-1 := by
    rw [pow_add,escala]
    have : 0<4^n := by positivity
    omega
  rcases le_total k 5 with b|b
  · exact f.trans (minimo g b)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le b
  rw [sumar,corte g]
  apply f.trans
  rw [show 3*(11*4^n)=2^(2*n)*33 by rw [escala];ring]
  exact final_mayor (by decide) (by omega)

theorem baja (n : ℕ) : ¬Resiste (5+(2*n+1)) (columna n) := by
  have v := (dato n).2
  have g : cinco (20*4^n) (columna n+2^(5+(2*n+1))*3) := by
    rw [pow_add,pow_succ 2 (2*n),escala]
    unfold cinco
    have : 0<4^n := by positivity
    omega
  intro r
  have h := r 5 (by omega)
  rw [corte g,pow_add,pow_succ 2 (2*n),escala] at h
  have : 0<4^n := by positivity
  omega

theorem pregunta (n : ℕ) : Dificil (5+2*n) (2*n+2) (3^(2*n)*6-1) := by
  have f := impar_n n
  have h := cola (dato n) (by decide : 0<6) (h:=2*n) (by rw [escala];ring)
  refine ⟨by omega,nueva_firma f h,fun j g=>?_⟩
  rw [←unica_copia f h g]
  exact resiste n

theorem siguiente (n : ℕ) :
    Nueva (5+(2*n+1)) (2*n+1+2) (3^(2*n+1)*3-1) ∧
    ¬Dificil (5+(2*n+1)) (2*n+1+2) (3^(2*n+1)*3-1) := by
  have f := par_n n
  have h := cola (dato n) (by decide : 0<3) (h:=2*n+1) (by rw [pow_succ,escala];ring)
  exact ⟨nueva_firma f h,fun g=>baja n (g.2.2 _ f)⟩

end CodexBAvocetasLaBajadaAlternaEnCadaPiso
#print axioms CodexBAvocetasLaBajadaAlternaEnCadaPiso.final_mayor
#print axioms CodexBAvocetasLaBajadaAlternaEnCadaPiso.resiste
#print axioms CodexBAvocetasLaBajadaAlternaEnCadaPiso.baja
#print axioms CodexBAvocetasLaBajadaAlternaEnCadaPiso.pregunta
#print axioms CodexBAvocetasLaBajadaAlternaEnCadaPiso.siguiente
