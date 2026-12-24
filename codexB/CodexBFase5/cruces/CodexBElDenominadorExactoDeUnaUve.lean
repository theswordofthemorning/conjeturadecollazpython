import CodexBElRelojDeDosViajeros

/- Codex B · R421. La primera V lleva la fracción reducida de la diferencia, aunque los dos mapas por separado pudieran carecer de fracción. -/
namespace CodexBElDenominadorExactoDeUnaUve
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

theorem escala (e : Exacta (dato x y a d) A) (t : d≤n) :
    Exacta (dato x y a n) (3^(n-d)*A) := by
  intro m
  have u := dvd_mul_of_dvd_right (e m) ((3:ℤ)^(n-d))
  unfold dato at *
  rw [mul_sub,←mul_assoc,←pow_add,Nat.sub_add_cancel t] at u
  exact u

theorem cancela (e : Exacta (dato x y a (d+1)) (3*A)) :
    Exacta (dato x y a d) A := by
  intro n
  apply separa.pow_left.dvd_of_dvd_mul_left
  have t := e n
  unfold dato at *
  rwa [pow_succ',mul_assoc,←mul_sub] at t

theorem anterior (u : Exacta (dato x y a (d+1)) A) :
    Entera (dato x y a d) ↔ (3:ℤ)∣A := by
  constructor
  · rintro ⟨r,t⟩
    have a₁ := (CodexBElRelojDeDosViajeros.exacta.mp (escala t (Nat.le_succ d))).2
    rw [(CodexBElRelojDeDosViajeros.exacta.mp u).2,←a₁,show d.succ-d=1 by omega,pow_one]
    exact dvd_mul_right _ _
  rintro ⟨r,rfl⟩
  exact ⟨r,cancela u⟩

theorem reducida : PrimeraV x y a d ↔
    ∃ A, Exacta (dato x y a d) A ∧ (d=0 ∨ ¬(3:ℤ)∣A) := by
  rw [CodexBElRelojDeDosViajeros.primera]
  constructor
  · rintro ⟨⟨A,u⟩,t⟩
    refine ⟨A,u,?_⟩
    cases d with
    | zero => exact Or.inl rfl
    | succ d => exact Or.inr (mt (anterior u).mpr (t d (by omega)))
  rintro ⟨A,u,t⟩
  refine ⟨⟨A,u⟩,?_⟩
  rintro i h ⟨r,w⟩
  cases d with
  | zero => omega
  | succ d =>
    have l := (anterior u).mp ⟨_,escala w (show i≤d by omega)⟩
    exact t.elim (by omega) (fun k=>k l)

theorem certificado : PrimeraV x y a d ↔
    iterar (a+d) x = iterar d y ∧ (d=0 ∨ ¬(3:ℤ)∣centro x y a d) := by
  rw [reducida]
  constructor
  · rintro ⟨A,u,t⟩
    obtain ⟨w,rfl⟩ := CodexBElRelojDeDosViajeros.exacta.mp u
    exact ⟨w,t⟩
  exact fun ⟨w,t⟩=>⟨_,CodexBElRelojDeDosViajeros.exacta.mpr ⟨w,rfl⟩,t⟩

end CodexBElDenominadorExactoDeUnaUve
#print axioms CodexBElDenominadorExactoDeUnaUve.escala
#print axioms CodexBElDenominadorExactoDeUnaUve.cancela
#print axioms CodexBElDenominadorExactoDeUnaUve.anterior
#print axioms CodexBElDenominadorExactoDeUnaUve.reducida
#print axioms CodexBElDenominadorExactoDeUnaUve.certificado
