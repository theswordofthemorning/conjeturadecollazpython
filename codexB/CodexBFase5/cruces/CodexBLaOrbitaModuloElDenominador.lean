import CodexBElMapaNoAdmiteTraslacionesEnteras

/- Codex B · R412. Sobre los mapas racionales toda la órbita de T se recupera mediante multiplicación modular por tres octavos. -/
namespace CodexBLaOrbitaModuloElDenominador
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

def factor (i k : ℕ) : ℤ := 3^i*(8^k-3^k)

theorem calcula (u : Lee x q p i r) (v : Lee x q p (i+k) s) :
    8^(i+k)*(r-s)=factor i k*p+q*(8^k*tinta i x-tinta (i+k) x) := by
  unfold Lee at u v
  unfold factor
  rw [pow_add,pow_add] at v
  rw [pow_add]
  linear_combination 8^k*u - v

theorem retorno (u : Siempre x q p) (f : q%2=1) (i k : ℕ) :
    iterar i x = iterar (i+k) x ↔ q∣factor i k*p := by
  obtain ⟨r,g⟩ := u i
  obtain ⟨s,h⟩ := u (i+k)
  have l := resto u g
  have t := resto u h
  have w : q∣8^(i+k)*(r-s) ↔ q∣factor i k*p := by
    rw [calcula g h,dvd_add_left (dvd_mul_right _ _)]
  rw [←w]
  constructor
  · intro e
    rw [e] at l
    rw [mismo l t,sub_self,mul_zero]
    exact dvd_zero _
  intro d
  have y := (impar f).symm.pow_right.dvd_of_dvd_mul_left d
  exact (modulo l t f y).1

theorem reducido (u : Siempre x q p) (f : q%2=1) (h : IsCoprime p q) (i k : ℕ) :
    iterar i x = iterar (i+k) x ↔ q∣factor i k := by
  rw [retorno u f]
  exact ⟨fun e=>h.symm.dvd_of_dvd_mul_right e,fun e=>dvd_mul_of_dvd_left e _⟩

theorem une (u : Siempre x q p) (v : Siempre y q s) (f : q%2=1)
    (i j : ℕ) : iterar i x = iterar j y ↔
    q∣8^j*3^i*p-8^i*3^j*s := by
  obtain ⟨r,h⟩ := u i
  obtain ⟨g,l⟩ := v j
  have a := resto u h
  have b := resto v l
  have w : q∣8^(i+j)*(r-g) ↔ q∣8^j*3^i*p-8^i*3^j*s := by
    have c : 8^(i+j)*(r-g)=8^j*3^i*p-8^i*3^j*s+q*(8^j*tinta i x-8^i*tinta j y) := by
      rw [pow_add]
      unfold Lee at h l
      linear_combination 8^j*h - 8^i*l
    rw [c,dvd_add_left (dvd_mul_right _ _)]
  rw [←w]
  constructor
  · intro e
    rw [e] at a
    rw [mismo a b,sub_self,mul_zero]
    exact dvd_zero _
  intro d
  exact (modulo a b f ((impar f).symm.pow_right.dvd_of_dvd_mul_left d)).1

theorem identitaria (u : Siempre x q p) (v : Siempre y q s) (f : q%2=1) :
    Identicos x y ↔ ∃ i j : ℕ, q∣8^j*3^i*p-8^i*3^j*s := by
  rw [CodexBIdentidad.shortcut]
  exact exists_congr fun i=>exists_congr fun j=>une u v f i j

end CodexBLaOrbitaModuloElDenominador
#print axioms CodexBLaOrbitaModuloElDenominador.calcula
#print axioms CodexBLaOrbitaModuloElDenominador.retorno
#print axioms CodexBLaOrbitaModuloElDenominador.reducido
#print axioms CodexBLaOrbitaModuloElDenominador.une
#print axioms CodexBLaOrbitaModuloElDenominador.identitaria
