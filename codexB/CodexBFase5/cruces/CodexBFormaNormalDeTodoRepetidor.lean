import CodexBElPeriodoYLaColaSonAritmeticos

/- Codex B · R416. Toda órbita con repetición tiene una representación racional reducida. La fracción es única y la descomposición separa la cola del ciclo. -/
namespace CodexBFormaNormalDeTodoRepetidor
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
open CodexBLaFraccionDeCadaBucle (Periodico Racional correccion vuelta antes construye tres impar_factor positivo_factor racional)
open CodexBNoHayEscapeRacional (codigo codigo_igual dos doble acotada equivalencia escapa)
open CodexBElPeriodoYLaColaSonAritmeticos (Forma impar_total sin_tres_factor divide_factor fechas orden cola)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

theorem parte_impar (t : q%2=1) (h : s∣q) : s%2=1 := by
  by_contra w
  have v : (2:ℤ)∣s := by omega
  have := v.trans h
  omega

theorem cancela (g : Siempre x q p) (t : q%2=1) (z : 0<s)
    (h : IsCoprime r s) (w : r*q=p*s) : s%2=1 ∧ Siempre x s r := by
  have u : s∣q := h.symm.dvd_of_dvd_mul_left (by rw [w];exact dvd_mul_left _ _)
  have e := parte_impar t u
  obtain ⟨a,v⟩ := u
  have f := parte_impar t (show a∣q by rw [v];exact dvd_mul_left _ _)
  rw [v,mul_comm s] at w g
  have l : p=a*r := by
    apply mul_right_cancel₀ z.ne'
    rw [←w]
    ring
  rw [l] at g
  refine ⟨e,fun n=>?_⟩
  obtain ⟨b,c⟩ := g n
  obtain ⟨k,_,m⟩ := divide c (impar f).symm
  exact ⟨k,m⟩

theorem fraccion_reducida (g : Siempre x q p) (t : q%2=1) (z : 0<q) :
    ∃ (s : ℕ) (r : ℤ), 0<s ∧ (s:ℤ)%2=1 ∧ IsCoprime r (s:ℤ) ∧ Siempre x s r := by
  let a := Rat.divInt p q
  have l : 0<(a.den:ℤ) := by exact_mod_cast a.den_pos
  have h : IsCoprime a.num (a.den:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by
    simpa using a.reduced)
  have w : a.num*q=p*a.den := (Rat.divInt_eq_divInt_iff l.ne' z.ne').mp
    (Rat.num_divInt_den a)
  obtain ⟨v,k⟩ := cancela g t l h w
  exact ⟨a.den,a.num,a.den_pos,v,h,k⟩

theorem normal (e : Racional x) : ∃ d q p, Forma x d q p := by
  obtain ⟨q,p,z,t,g⟩ := e
  obtain ⟨s,r,a,b,h,w⟩ := fraccion_reducida g t z
  obtain ⟨d,k,l,m⟩ := Nat.exists_eq_pow_mul_and_not_dvd a.ne' 3 (by decide)
  have v : (s:ℤ)=3^d*(k:ℤ) := by exact_mod_cast m
  have u : IsCoprime (k:ℤ) 3 := Int.isCoprime_iff_nat_coprime.mpr (by
    simpa using (Nat.prime_three.coprime_iff_not_dvd.mpr l).symm)
  have k₀ : 0<k := by
    by_contra! kk
    rw [show k=0 by omega,mul_zero] at m
    omega
  have f := parte_impar b (show (k:ℤ)∣s by rw [v];exact dvd_mul_left _ _)
  rw [v] at h w
  exact ⟨d,k,r,by omega,f,u,h,w⟩

theorem caracterizacion : (∃ d q p, Forma x d q p) ↔ Periodico x := by
  refine ⟨?_,fun e=>normal (racional e)⟩
  rintro ⟨d,q,p,g⟩
  obtain ⟨k,w,_,h⟩ := orden g
  exact ⟨d,k,w,(fechas g d w).mpr ⟨le_rfl,h⟩⟩

end CodexBFormaNormalDeTodoRepetidor
#print axioms CodexBFormaNormalDeTodoRepetidor.parte_impar
#print axioms CodexBFormaNormalDeTodoRepetidor.cancela
#print axioms CodexBFormaNormalDeTodoRepetidor.fraccion_reducida
#print axioms CodexBFormaNormalDeTodoRepetidor.normal
#print axioms CodexBFormaNormalDeTodoRepetidor.caracterizacion
