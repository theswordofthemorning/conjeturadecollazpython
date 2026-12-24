import CodexBLaIgualdadIdentitariaSinHipotesis

/- Codex B · R420. Para cada desfase, una sola diferencia reconoce todas las V. El primer exponente de tres que la vuelve entera es la fecha de la primera coincidencia. -/
namespace CodexBElRelojDeDosViajeros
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 3000000

def giro (x y a n : ℕ) := 3^a*W x n-8^a*W y n

def dato (x y a d n : ℕ) := 3^d*giro x y a n

def centro (x y a d : ℕ) := 8^a*tinta d y-tinta (a+d) x

def PrimeraV (x y a d : ℕ) :=
  iterar (a+d) x = iterar d y ∧ ∀ i<d, iterar (a+i) x≠iterar i y

theorem igual (x y a d n : ℕ) :
    linea x y (a+d) d n=8^d*dato x y a d n := by
  unfold linea dato giro
  rw [pow_add,pow_add]
  ring

theorem coord (x y a d : ℕ) :
    cruce x y (a+d) d=8^d*centro x y a d := by
  unfold cruce centro
  rw [pow_add]
  ring

theorem movimiento (x y a d n : ℕ) :
    (8:ℤ)^n∣dato x y a d n-centro x y a d-
      8^(a+d)*(W (iterar (a+d) x) n-W (iterar d y) n) := by
  obtain ⟨u,t⟩ := mueve x (a+d) n
  obtain ⟨v,h⟩ := mueve y d n
  rw [pow_add,pow_add] at t
  unfold dato giro centro
  rw [pow_add]
  exact ⟨u-8^a*v,by linear_combination t-8^a*h⟩

theorem exacta : Exacta (dato x y a d) A ↔
    iterar (a+d) x = iterar d y ∧ A=centro x y a d := by
  constructor
  · intro e
    have t : Exacta (linea x y (a+d) d) (8^d*A) := by
      intro n
      rw [igual,←mul_sub]
      exact dvd_mul_of_dvd_right (e n) _
    obtain ⟨h,u⟩ := CodexBLaIgualdadIdentitariaSinHipotesis.exacta.mp t
    rw [coord] at u
    exact ⟨h,mul_left_cancel₀ (by positivity) u⟩
  rintro ⟨e,rfl⟩ n
  have t := movimiento x y a d n
  rw [e,sub_self,mul_zero,sub_zero] at t
  rw [←neg_sub]
  exact dvd_neg.mpr t

theorem reloj : Entera (dato x y a d) ↔ iterar (a+d) x = iterar d y :=
  ⟨fun ⟨_,v⟩=>(exacta.mp v).1,fun e=>⟨_,exacta.mpr ⟨e,rfl⟩⟩⟩

theorem primera : PrimeraV x y a d ↔
    Entera (dato x y a d) ∧ ∀ i<d, ¬Entera (dato x y a i) := by
  simp only [PrimeraV,reloj]

theorem dos_sentidos : Identicos x y ↔
    ∃ a d, Entera (dato x y a d) ∨ Entera (dato y x a d) := by
  rw [CodexBIdentidad.shortcut]
  simp only [reloj]
  constructor
  · rintro ⟨i,j,t⟩
    rcases le_total j i with h|h
    · exact ⟨i-j,j,Or.inl (by rw [Nat.sub_add_cancel h];exact t)⟩
    exact ⟨j-i,i,Or.inr (by rw [Nat.sub_add_cancel h];exact t.symm)⟩
  rintro ⟨a,d,t|t⟩
  · exact ⟨_,_,t⟩
  exact ⟨_,_,t.symm⟩

end CodexBElRelojDeDosViajeros
#print axioms CodexBElRelojDeDosViajeros.igual
#print axioms CodexBElRelojDeDosViajeros.coord
#print axioms CodexBElRelojDeDosViajeros.movimiento
#print axioms CodexBElRelojDeDosViajeros.exacta
#print axioms CodexBElRelojDeDosViajeros.reloj
#print axioms CodexBElRelojDeDosViajeros.primera
#print axioms CodexBElRelojDeDosViajeros.dos_sentidos
