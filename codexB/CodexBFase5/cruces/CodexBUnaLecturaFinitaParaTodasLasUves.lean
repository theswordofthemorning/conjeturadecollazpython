import CodexBElHuecoEnLaLecturaDeUnaUve

/- Codex B · R423. Fijado el horizonte de fechas se calcula una única longitud de mapa que reconoce todos los cruces reales, sus desfases y las primeras V. -/
namespace CodexBUnaLecturaFinitaParaTodasLasUves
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
open CodexBElHuecoEnLaLecturaDeUnaUve (Radio Disco pequeno coincide disco)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

def Suficiente (x y m N : ℕ) := 3^m*(max x y+1)<2^N

def LeeV (x y a d N : ℕ) (r : ℤ) :=
  ∃ A : ℤ, (8:ℤ)^N∣dato x y a d N-A ∧ Radio (a+d) r A

def LeePrimera (x y a d N : ℕ) :=
  ∃ A : ℤ, (8:ℤ)^N∣dato x y a d N-A ∧ Radio (a+d) 4 A ∧ (d=0 ∨ ¬(3:ℤ)∣A)

theorem sobra (w : Suficiente x y m N) (l : i≤m) (t : z≤max x y) :
    Sobra z i (N-i) := by
  unfold Suficiente at w
  have v := (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3) l)
    (Nat.add_le_add_right t 1)).trans_lt w
  exact v.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem ancho (w : Suficiente x y m N) (l : i≤m) : i<N := by
  unfold Suficiente at w
  have t := (Nat.pow_le_pow_right (by decide : 0<3) l).trans
    (Nat.le_mul_of_pos_right (3^m) (Nat.succ_pos (max x y)))
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left (by decide : 2≤3) i).trans_lt (t.trans_lt w))

theorem fecha (w : Suficiente x y m N) (l : a+d≤m) (u : 1≤r) (v : r≤4) :
    LeeV x y a d N r ↔ iterar (a+d) x = iterar d y := by
  have b := ancho w l
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le b.le
  change Disco x y a d k r ↔ _
  rw [disco u v]
  have t := sobra w l (le_max_left ..)
  have h := sobra w (show d≤m by omega) (le_max_right ..)
  rw [Nat.add_sub_cancel_left] at t
  have y₀ : iterar d y+1<2^k := by
    apply alto
    unfold Sobra at *
    apply lt_of_mul_lt_mul_left _ (show 0<3^a by positivity).le
    rw [←mul_assoc,←pow_add]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) a))
    rw [←pow_add,show a+(d+k)=a+d+k by omega]
    unfold Suficiente at w
    exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) l)
      (Nat.add_le_add_right (le_max_right x y) 1)).trans_lt w
  have x₀ := alto t
  exact ⟨fun h=>h.eq_of_lt_of_lt (by omega) (by omega),fun e=>by rw [e]⟩

theorem primera (w : Suficiente x y m N) (l : a+d≤m) :
    LeePrimera x y a d N ↔ PrimeraV x y a d := by
  rw [CodexBElDenominadorExactoDeUnaUve.certificado]
  constructor
  · rintro ⟨A,h,t,b⟩
    have e := (fecha w l (by decide : (1:ℤ)≤4) le_rfl).mp ⟨_,h,t⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (ancho w l).le
    rw [CodexBElHuecoEnLaLecturaDeUnaUve.unico h t] at b
    exact ⟨e,b⟩
  rintro ⟨e,b⟩
  have u := (CodexBElRelojDeDosViajeros.exacta.mpr ⟨e,rfl⟩) N
  obtain ⟨v,t⟩ := pequeno x y a d
  have z : 0<(8:ℤ)^(a+d) := by positivity
  exact ⟨_,by rw [←neg_sub];exact dvd_neg.mpr u,⟨by omega,by omega⟩,b⟩

end CodexBUnaLecturaFinitaParaTodasLasUves
#print axioms CodexBUnaLecturaFinitaParaTodasLasUves.sobra
#print axioms CodexBUnaLecturaFinitaParaTodasLasUves.ancho
#print axioms CodexBUnaLecturaFinitaParaTodasLasUves.fecha
#print axioms CodexBUnaLecturaFinitaParaTodasLasUves.primera
