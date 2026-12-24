import CodexBElDenominadorExactoDeUnaUve

/- Codex B · R422. La zona central de cada lectura finita está separada por un hueco de razón cuatro. Leer una fracción del módulo distingue todo el prefijo de paridad. -/
namespace CodexBElHuecoEnLaLecturaDeUnaUve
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
open CodexBElDesplazamientoDelMapaCompleto (W derecha coeficiente mueve desplaza)
open CodexBLaIgualdadIdentitariaSinHipotesis (linea cruce Exacta Entera encuentro universal)
open CodexBElRelojDeDosViajeros (giro dato centro PrimeraV movimiento dos_sentidos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

def Radio (m : ℕ) (r A : ℤ) := -(r*8^m)<5*A ∧ 5*A<r*8^m

def Disco (x y a d k : ℕ) (r : ℤ) :=
  ∃ A : ℤ, (8:ℤ)^(a+d+k)∣dato x y a d (a+d+k)-A ∧ Radio (a+d) r A

theorem pequeno (x y a d : ℕ) : Radio (a+d) 1 (centro x y a d) := by
  obtain ⟨v,t⟩ := rango (a+d) x
  obtain ⟨w,h⟩ := rango d y
  have b := mul_le_mul_of_nonneg_left h (by positivity : 0≤(8:ℤ)^a)
  have c := mul_nonneg (by positivity : 0≤(8:ℤ)^a) w
  have g : 0<(3:ℤ)^(a+d) := by positivity
  have u : 0<(8:ℤ)^a*3^d := by positivity
  unfold Radio centro
  rw [pow_add]
  constructor <;> linarith only [v,t,b,c,g,u,pow_add (8:ℤ) a d]

theorem coincide (x y a d k : ℕ) :
    (8:ℤ)^(a+d+k)∣dato x y a d (a+d+k)-centro x y a d ↔
      iterar (a+d) x ≡ iterar d y [MOD 2^k] := by
  have h := movimiento x y a d (a+d+k)
  have u := corta (derecha (iterar (a+d) x) (a+d+k)) (Nat.le_add_left k (a+d))
  have v := corta (derecha (iterar d y) (a+d+k)) (Nat.le_add_left k (a+d))
  rw [lee_residuo (by decide) u v]
  rw [pow_add _ (a+d)] at h ⊢
  constructor
  · intro e
    have l := dvd_sub e h
    rw [sub_sub_cancel] at l
    exact (Int.mul_dvd_mul_iff_left (by positivity : (8:ℤ)^(a+d)≠0)).mp l
  intro e
  have v := dvd_add h (mul_dvd_mul_left ((8:ℤ)^(a+d)) e)
  rwa [sub_add_cancel] at v

theorem unico (h : (8:ℤ)^(a+d+k)∣dato x y a d (a+d+k)-A) (t : Radio (a+d) 4 A) :
    A=centro x y a d := by
  have l := movimiento x y a d (a+d+k)
  have o : (8:ℤ)^(a+d)∣8^(a+d+k) := pow_dvd_pow _ (by omega)
  have f := dvd_add (o.trans l) (dvd_mul_right ((8:ℤ)^(a+d))
    (W (iterar (a+d) x) (a+d+k)-W (iterar d y) (a+d+k)))
  rw [sub_add_cancel] at f
  have e := dvd_sub f (o.trans h)
  rw [sub_sub_sub_cancel_left] at e
  obtain ⟨m,n⟩ := pequeno x y a d
  obtain ⟨r,s⟩ := t
  have z : 0<(8:ℤ)^(a+d) := by positivity
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e (by omega))

theorem disco (l : 1≤r) (v : r≤4) :
    Disco x y a d k r ↔ iterar (a+d) x ≡ iterar d y [MOD 2^k] := by
  have u : 0<(8:ℤ)^(a+d) := by positivity
  rw [←coincide]
  constructor
  · rintro ⟨A,h,t⟩
    have g := mul_le_mul_of_nonneg_right v u.le
    have := unico h (by unfold Radio at *;constructor <;> linarith)
    rwa [this] at h
  intro w
  refine ⟨_,w,?_⟩
  obtain ⟨b,c⟩ := pequeno x y a d
  have g := mul_le_mul_of_nonneg_right l u.le
  unfold Radio
  constructor <;> linarith

end CodexBElHuecoEnLaLecturaDeUnaUve
#print axioms CodexBElHuecoEnLaLecturaDeUnaUve.pequeno
#print axioms CodexBElHuecoEnLaLecturaDeUnaUve.coincide
#print axioms CodexBElHuecoEnLaLecturaDeUnaUve.unico
#print axioms CodexBElHuecoEnLaLecturaDeUnaUve.disco
