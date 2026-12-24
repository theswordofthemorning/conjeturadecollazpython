import CodexBElUmbralParaDosEnterosPositivos

/- Codex B · R425. Igualdad en el límite de resolución contra el punto 1. Sólo una racha íntegra de impares puede crear la falsa coincidencia. -/
namespace CodexBLaIgualdadEnElBorde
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
open CodexBUnaLecturaFinitaParaTodasLasUves (Suficiente LeeV LeePrimera)
open CodexBElUmbralParaDosEnterosPositivos (Justo positivos justo)
open CodexBEncuentroDieciseis (viajero)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

def Borde (x m k : ℕ) := 3^m*(x+1)=2^m*(2^k+2)

theorem extremos (l : 0<z) (t : z≤2^k+1) (h : z ≡ 1 [MOD 2^k]) :
    z=1 ∨ z=2^k+1 := by
  by_cases b : z≤2^k
  · exact Or.inl (positivos l (by decide) b (Nat.one_le_pow _ _ (by decide)) h)
  exact Or.inr (by omega)

theorem fuerza (g : Borde x m k) (w : iterar m x=2^k+1) : 2^m∣x+1 := by
  unfold Borde at g
  have u : peso m x=m := by
    have v := Cota.tope m x
    have t := primer (d:=m) (x:=x) rfl (le_refl (peso m x))
    rw [w,show 2^k+1+1=2^k+2 by omega] at t
    obtain ⟨d,b⟩ := Nat.exists_eq_add_of_le v
    by_contra h
    have s : 0<d := by omega
    have a := Nat.mul_le_mul_left (2^d) t
    rw [←mul_assoc,←pow_add,add_comm d,←b,←g,←mul_assoc] at a
    have e := Nat.le_of_mul_le_mul_right a (Nat.succ_pos _)
    have f : 2^d*3^peso m x<3^m := by
      calc
        _ < 3^d*3^peso m x := Nat.mul_lt_mul_of_pos_right
          (Nat.pow_lt_pow_left (by decide) s.ne') (by positivity)
        _ = 3^m := by rw [←pow_add,add_comm d,←b]
    omega
  exact (Nat.Coprime.pow m m (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left
    ⟨_,CodexBPrimeraTrasLaRacha.extremo u⟩

theorem borde (p : 0<x) (g : Borde x m k) :
    (Disco x 1 m 0 k 1 ∧ iterar m x≠1) ↔ 2^m∣x+1 := by
  rw [disco (by decide) (by decide),add_zero,iterar]
  constructor
  · rintro ⟨t,v⟩
    have a := primer (d:=m) (x:=x) rfl (Cota.tope m x)
    rw [show 3^m*(x+1)=2^m*(2^k+2) from g] at a
    have b := Nat.le_of_mul_le_mul_left a (show 0<2^m by positivity)
    exact fuerza g ((extremos (positivo p _) (by omega) t).resolve_left v)
  intro e
  have w := CodexBPrimeraTrasLaRacha.extremo (CodexBImpulsoDelUltimo.racha e le_rfl).2
  rw [show 3^m*(x+1)=2^m*(2^k+2) from g] at w
  have u := Nat.eq_of_mul_eq_mul_left (show 0<2^m by positivity) w
  rw [show iterar m x=2^k+1 by omega]
  have z : 0<2^k := by positivity
  exact ⟨by simp [Nat.ModEq],by omega⟩

end CodexBLaIgualdadEnElBorde
#print axioms CodexBLaIgualdadEnElBorde.extremos
#print axioms CodexBLaIgualdadEnElBorde.fuerza
#print axioms CodexBLaIgualdadEnElBorde.borde
