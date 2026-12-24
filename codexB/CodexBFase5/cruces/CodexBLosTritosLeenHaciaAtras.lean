import CodexBUnaFraccionUnaSemilla

/- Codex B · R410. La misma suma guarda el prefijo en los bits y el sufijo en los tritos. Cada dirección determina la palabra entera. -/
namespace CodexBLosTritosLeenHaciaAtras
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

theorem ultima (x n : ℕ) : tinta (n+1) x=3*tinta n x+8^n*↑(bits x n) := by
  rw [parte]
  simp [bits,tinta]

theorem termina (t : (3:ℤ)^(n+1) ∣ tinta (n+1) x-tinta (n+1) y) :
    bits x n=bits y n ∧ (3:ℤ)^n∣tinta n x-tinta n y := by
  rw [ultima,ultima,pow_succ'] at t
  have h : (3:ℤ)∣tinta (n+1) x-tinta (n+1) y := by
    rw [ultima,ultima]
    exact (dvd_mul_right _ _).trans t
  rw [ultima,ultima] at h
  have e : (3:ℤ)∣(bits x n:ℤ)-↑(bits y n) := by
    apply (separa.symm.pow_right (n:=n)).dvd_of_dvd_mul_left
    rw [mul_sub]
    obtain ⟨a,b⟩ := h
    exact ⟨a-tinta n x+tinta n y,by linear_combination b⟩
  have w : bits x n=bits y n := by unfold bits at *;omega
  rw [w,add_sub_add_right_eq_sub,←mul_sub] at t
  exact ⟨w,(Int.mul_dvd_mul_iff_left (by decide : (3:ℤ)≠0)).mp t⟩

theorem atras : (3:ℤ)^n∣tinta n x-tinta n y ↔ x ≡ y [MOD 2^n] := by
  rw [←criterio]
  refine ⟨?_,fun h=>by rw [pares h,sub_self];exact dvd_zero _⟩
  induction n with
  | zero => intro _ i h;omega
  | succ n ih =>
    intro h i t
    obtain ⟨u,v⟩ := termina h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ t) with l|rfl
    · exact ih v _ l
    exact u

theorem sufijo (x y m n : ℕ) :
    (3:ℤ)^n ∣ tinta (m+n) x-tinta (m+n) y ↔ iterar m x ≡ iterar m y [MOD 2^n] := by
  rw [parte,parte,←atras,add_sub_add_comm,←mul_sub,←mul_sub]
  constructor
  · intro h
    exact separa.symm.pow.dvd_of_dvd_mul_left
      ((dvd_add_right (dvd_mul_right _ _)).mp h)
  intro t
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right t _)

theorem prefijo (x y m n : ℕ) :
    (8:ℤ)^m ∣ tinta (m+n) x-tinta (m+n) y ↔ x ≡ y [MOD 2^m] := by
  rw [parte,parte,add_sub_add_comm,←mul_sub,←mul_sub]
  constructor
  · intro h
    have g : (8:ℤ)^m∣tinta m x-tinta m y :=
      separa.pow.dvd_of_dvd_mul_left ((dvd_add_left (dvd_mul_right _ _)).mp h)
    obtain ⟨a,b⟩ := rango m x
    obtain ⟨c,d⟩ := rango m y
    have z : 0<(3:ℤ)^m := by positivity
    have : 0<(8:ℤ)^m := by positivity
    have w := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs g (by omega)
    exact atras.mp (by rw [w];exact dvd_zero _)
  intro t
  rw [pares (criterio.mpr t),sub_self,mul_zero,zero_add]
  exact dvd_mul_right _ _

end CodexBLosTritosLeenHaciaAtras
#print axioms CodexBLosTritosLeenHaciaAtras.ultima
#print axioms CodexBLosTritosLeenHaciaAtras.termina
#print axioms CodexBLosTritosLeenHaciaAtras.atras
#print axioms CodexBLosTritosLeenHaciaAtras.sufijo
#print axioms CodexBLosTritosLeenHaciaAtras.prefijo
