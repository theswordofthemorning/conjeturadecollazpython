import CodexBElCincuentaYCincoDistingueElCiclo

/- Codex B · R418. Trasladar la fecha en la codificación. Sólo se usan enteros y congruencias, también para mapas sin representación racional. -/
namespace CodexBElDesplazamientoDelMapaCompleto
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
open CodexBFormaNormalDeTodoRepetidor (parte_impar cancela fraccion_reducida normal caracterizacion)
open CodexBElCincuentaYCincoDistingueElCiclo (minimo unica_forma trivial marca entrada alternativas)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

def W (x n : ℕ) := cifra x n 1

theorem derecha (x n : ℕ) : Admite x 1 (W x n) n := lee_cifra ..

theorem coeficiente (u : Admite x q p n) :
    (8:ℤ)^n∣p-q*W x n := by
  obtain ⟨r,e⟩ := derecha x n
  have v := escala e q
  rw [mul_one] at v
  exact inicio u ⟨_,v⟩

theorem lee : Admite x q p n ↔ (8:ℤ)^n∣p-q*W x n := by
  refine ⟨coeficiente,fun v=>?_⟩
  obtain ⟨r,e⟩ := derecha x n
  have u := escala e q
  rw [mul_one] at u
  exact CodexBUnaSolaCifraDeBaseOcho.traslada ⟨_,u⟩ (Int.modEq_iff_dvd.mpr v)

theorem racional : Siempre x q p ↔ ∀ n, (8:ℤ)^n∣p-q*W x n :=
  forall_congr' fun _=>lee

theorem mueve (x i n : ℕ) :
    (8:ℤ)^n ∣ 3^i*W x n+tinta i x-8^i*W (iterar i x) n := by
  obtain ⟨s,h⟩ := derecha x (i+n)
  obtain ⟨r,v,u⟩ := abre h
  have w := inicio (derecha x n) (corta ⟨s,h⟩ (Nat.le_add_left n i))
  have z := inicio (show Admite (iterar i x) 1 r n from ⟨s,u⟩) (derecha _ _)
  obtain ⟨a,f⟩ := w
  obtain ⟨b,g⟩ := z
  unfold Lee at v
  refine ⟨3^i*a+8^i*b,?_⟩
  linear_combination 3^i*f + 8^i*g - v

theorem desplaza : Desplaza x y n A ↔ (8:ℤ)^n ∣ A-(W x n-W y n) := by
  have a := mueve x n n
  have b := mueve y n n
  obtain ⟨u,h⟩ := a
  obtain ⟨v,t⟩ := b
  unfold Desplaza
  constructor
  · rintro ⟨r,s⟩
    apply (separa.pow (n:=n)).dvd_of_dvd_mul_left
    refine ⟨r-u+v-W (iterar n x) n+W (iterar n y) n,?_⟩
    linear_combination s - h + t
  rintro ⟨r,s⟩
  refine ⟨3^n*r+u-v+W (iterar n x) n-W (iterar n y) n,?_⟩
  linear_combination 3^n*s + h - t

end CodexBElDesplazamientoDelMapaCompleto
#print axioms CodexBElDesplazamientoDelMapaCompleto.derecha
#print axioms CodexBElDesplazamientoDelMapaCompleto.coeficiente
#print axioms CodexBElDesplazamientoDelMapaCompleto.lee
#print axioms CodexBElDesplazamientoDelMapaCompleto.racional
#print axioms CodexBElDesplazamientoDelMapaCompleto.mueve
#print axioms CodexBElDesplazamientoDelMapaCompleto.desplaza
