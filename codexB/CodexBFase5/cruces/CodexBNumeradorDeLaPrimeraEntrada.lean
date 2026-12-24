import CodexBLaEntradaPorElCuatro

/- Codex B · R404. Numerador reducido en el primer contacto con el ciclo. Se recupera la fecha por el tamaño real o por el denominador. -/
namespace CodexBNumeradorDeLaPrimeraEntrada
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBCopiasEnProgresion (positivo)
open CodexBDosBloquesDeParidad (Iguales criterio)
open IgualdadIdentitaria (Identicos LlegaA1 Collatz llega_a_1_iff)
open CodexBUnDigitoEnTresFechas (tinta Lee Admite Siempre separa cero uno parte prolonga abre corta prueba unico)
open CodexBLaUnicaFraccionDeUnMapa (escala divide inicio escala_total mismo cruza resto pega)
open CodexBElIntervaloDeDoceEnteros (den Cabe rango absorbe dentro atrapa)
open CodexBCuatroEstadosTrasLaContraccion (avanza decodifica)
open CodexBPrecioInverso (primer)
open CodexBLecturaQueFuerzaElCiclo (Final Sobra reconoce alto forzado chico cabe sobra)
open CodexBLaEntradaPorElCuatro (Entrada unica cambia ciclo bucle llega existe ultimo tinta_ultima)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

def extremo (x d : ℕ) : ℤ := if iterar d x=1 then 3 else 8

def num (x d : ℕ) : ℤ := 8^d*extremo x d-55*tinta d x

theorem final (e : Entrada x d) : Final (iterar d x) (extremo x d) := by
  rcases e.1 with t|t <;> simp [Final,extremo,t]

theorem lee (x d : ℕ) : Lee x (den d) (num x d) d (3^d*extremo x d) := by
  unfold Lee num den
  ring

theorem completa (e : Entrada x d) : Siempre x (den d) (num x d) :=
  pega (lee x d) (escala_total (ciclo (final e)) (3^d))

theorem forma (e : Entrada x (d+1)) :
    num x (d+1)=8^(d+2)-3*(55*tinta d x) := by
  unfold num extremo
  rw [(ultimo e).2,ite_eq_right (by decide : (2:ℕ)≠1),tinta_ultima e,pow_succ _ (d+1)]
  ring

theorem sin_cinco_ni_once (e : Entrada x d) : IsCoprime (num x d) 55 := by
  have u : IsCoprime (8:ℤ) 55 := Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
  have v : IsCoprime (extremo x d) 55 := by
    rcases final e with ⟨_,t⟩|⟨_,t⟩ <;> rw [t] <;> exact Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
  rw [num,sub_eq_add_neg,←mul_neg]
  exact (u.pow_left.mul_left v).add_mul_left_left _

theorem sin_tres (e : Entrada x (d+1)) : IsCoprime (num x (d+1)) 3 := by
  rw [forma e,sub_eq_add_neg,←mul_neg]
  exact separa.pow_left.add_mul_left_left _

theorem reducida (e : Entrada x d) : IsCoprime (num x d) (den d) := by
  have h := sin_cinco_ni_once e
  cases d with
  | zero => simpa [den] using h
  | succ d => exact (sin_tres e).pow_right.mul_right h

theorem altura_positiva (e : Entrada x (d+1)) :
    31*8^d+33*3^d≤num x (d+1) ∧ num x (d+1)≤8^(d+2) := by
  obtain ⟨g,h⟩ := rango d x
  rw [forma e,pow_add]
  norm_num
  omega

theorem altura (e : Entrada x d) : 3*8^d≤num x d ∧ num x d≤8*8^d := by
  cases d with
  | zero =>
    unfold num
    rcases final e with ⟨_,t⟩|⟨_,t⟩ <;> norm_num [t,tinta]
  | succ d =>
    have z := altura_positiva e
    rw [pow_add _ d 2] at z
    rw [pow_succ]
    have : 0≤(3:ℤ)^d := by positivity
    have : 0≤(8:ℤ)^d := by positivity
    norm_num at z
    omega

end CodexBNumeradorDeLaPrimeraEntrada
#print axioms CodexBNumeradorDeLaPrimeraEntrada.final
#print axioms CodexBNumeradorDeLaPrimeraEntrada.lee
#print axioms CodexBNumeradorDeLaPrimeraEntrada.completa
#print axioms CodexBNumeradorDeLaPrimeraEntrada.forma
#print axioms CodexBNumeradorDeLaPrimeraEntrada.sin_cinco_ni_once
#print axioms CodexBNumeradorDeLaPrimeraEntrada.sin_tres
#print axioms CodexBNumeradorDeLaPrimeraEntrada.reducida
#print axioms CodexBNumeradorDeLaPrimeraEntrada.altura_positiva
#print axioms CodexBNumeradorDeLaPrimeraEntrada.altura
