import CodexBLaOrbitaModuloElDenominador

/- Codex B · R413. Todo bucle con cualquier cola construye su propia fracción mediante la corrección entre las dos fechas de encuentro. -/
namespace CodexBLaFraccionDeCadaBucle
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
open CodexBNumeradorDeLaPrimeraEntrada (extremo num final lee completa forma sin_tres reducida altura_positiva altura)
open CodexBElDenominadorEsElReloj (perpetua resuelve denominador precio dilata exacto fecha finita criterio8)
open CodexBUnaSolaCifraDeBaseOcho (cifra acota lee_cifra exacta escala_cifra cierra)
open CodexBComparacionQueRecuperaLaEntrada (comun tamano recupera aparece excluido)
open CodexBLaDistanciaSeTriplica (pares difieren cabeza distancia)
open CodexBUnaFraccionUnaSemilla (lee_residuo misma_cifra misma fraccion)
open CodexBLosTritosLeenHaciaAtras (ultima termina atras sufijo prefijo)
open CodexBElMapaNoAdmiteTraslacionesEnteras (Desplaza Breve rigida entera impar resta modulo)
open CodexBLaOrbitaModuloElDenominador (factor calcula retorno reducido une identitaria)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

def Periodico (x : ℕ) := ∃ i k, 0<k ∧ iterar i x = iterar (i+k) x

def Racional (x : ℕ) := ∃ q p : ℤ, 0<q ∧ q%2=1 ∧ Siempre x q p

def correccion (x i k : ℕ) : ℤ := tinta (i+k) x-8^k*tinta i x

theorem multiplo (e : iterar k x=x) (h : Lee x q p k p) (n : ℕ) :
    Lee x q p (n*k) p := by
  induction n with
  | zero => rw [zero_mul,cero]
  | succ n ih =>
    rw [Nat.succ_mul,add_comm]
    exact prolonga h (by rw [e];exact ih)

theorem vuelta (w : 0<k) (e : iterar k x=x) : Siempre x (8^k-3^k) (tinta k x) := by
  intro n
  have t : Lee x (8^k-3^k) (tinta k x) k (tinta k x) := by unfold Lee;ring
  exact corta ⟨_,multiplo e t n⟩ (Nat.le_mul_of_pos_right n w)

theorem antes (x i : ℕ) (g : Siempre (iterar i x) q p) :
    Siempre x (3^i*q) (8^i*p-q*tinta i x) := by
  apply pega _ (escala_total g (3^i))
  unfold Lee
  ring

theorem construye (w : 0<k) (e : iterar i x = iterar (i+k) x) :
    Siempre x (factor i k) (correccion x i k) := by
  rw [sumar] at e
  rw [factor,correccion,parte,
    show 3^k*tinta i x+8^i*tinta k (iterar i x)-8^k*tinta i x=
      8^i*tinta k (iterar i x)-(8^k-3^k)*tinta i x by ring]
  exact antes x i (vuelta w e.symm)

theorem tres (i : ℕ) : (3:ℤ)^i%2=1 := by
  induction i with
  | zero => decide
  | succ i ih => rw [pow_succ,Int.mul_emod,ih];decide

theorem impar_factor (i : ℕ) (w : 0<k) : factor i k%2=1 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero w.ne'
  have t : (8:ℤ)^(r+1)%2=0 := by rw [pow_succ,Int.mul_emod];omega
  rw [factor,Int.mul_emod,tres,Int.sub_emod,t,tres]
  decide

theorem positivo_factor (i : ℕ) (w : 0<k) : 0<factor i k :=
  mul_pos (by positivity) (sub_pos.mpr (pow_lt_pow_left₀ (by decide) (by decide) w.ne'))

theorem racional (e : Periodico x) : Racional x := by
  obtain ⟨i,k,w,h⟩ := e
  exact ⟨_,_,positivo_factor i w,impar_factor i w,construye w h⟩

end CodexBLaFraccionDeCadaBucle
#print axioms CodexBLaFraccionDeCadaBucle.multiplo
#print axioms CodexBLaFraccionDeCadaBucle.vuelta
#print axioms CodexBLaFraccionDeCadaBucle.antes
#print axioms CodexBLaFraccionDeCadaBucle.construye
#print axioms CodexBLaFraccionDeCadaBucle.tres
#print axioms CodexBLaFraccionDeCadaBucle.impar_factor
#print axioms CodexBLaFraccionDeCadaBucle.positivo_factor
#print axioms CodexBLaFraccionDeCadaBucle.racional
