import CodexBUnaLecturaFinitaParaTodasLasUves
import CodexBPosicionDeLaMitad

/- Codex B · R424. Para enteros estrictamente positivos se pueden conceder dos unidades más en el umbral. En la igualdad se construirán alarmas falsas. -/
namespace CodexBElUmbralParaDosEnterosPositivos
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

def Justo (x y m k : ℕ) := 3^m*(max x y+1)<2^m*(2^k+2)

theorem tamano (t : Justo x y m k) (l : i≤m) (w : z≤max x y) :
    iterar i z≤2^k := by
  have h := primer (d:= i) (x:=z) rfl ((Cota.tope i z).trans l)
  have e := Nat.lt_of_mul_lt_mul_left (h.trans_lt
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_right w 1)).trans_lt t))
  omega

theorem positivos (p : 0<x) (q : 0<y) (l : x≤2^k) (t : y≤2^k)
    (u : x ≡ y [MOD 2^k]) : x=y := by
  have h : x-1 ≡ y-1 [MOD 2^k] :=
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (by
      rw [Nat.sub_add_cancel p,Nat.sub_add_cancel q];exact u)
  have e := h.eq_of_lt_of_lt (by omega) (by omega)
  omega

theorem justo (p : 0<x) (q : 0<y) (t : Justo x y (a+d) k) (l : 1≤r) (v : r≤4) :
    Disco x y a d k r ↔ iterar (a+d) x = iterar d y := by
  rw [disco l v]
  exact ⟨positivos (positivo p _) (positivo q _) (tamano t le_rfl (le_max_left ..))
    (tamano t (Nat.le_add_left _ _) (le_max_right ..)),fun e=>by rw [e]⟩

theorem primera (p : 0<x) (q : 0<y) (t : Justo x y (a+d) k) :
    LeePrimera x y a d (a+d+k) ↔ PrimeraV x y a d := by
  rw [CodexBElDenominadorExactoDeUnaUve.certificado]
  constructor
  · rintro ⟨A,h,w,b⟩
    have e := (justo p q t (by decide : (1:ℤ)≤4) le_rfl).mp ⟨_,h,w⟩
    rw [CodexBElHuecoEnLaLecturaDeUnaUve.unico h w] at b
    exact ⟨e,b⟩
  rintro ⟨e,b⟩
  obtain ⟨A,h,w⟩ := (justo p q t (by decide : (1:ℤ)≤4) le_rfl).mpr e
  have u := CodexBElHuecoEnLaLecturaDeUnaUve.unico h w
  subst A
  exact ⟨_,h,w,b⟩

end CodexBElUmbralParaDosEnterosPositivos
#print axioms CodexBElUmbralParaDosEnterosPositivos.tamano
#print axioms CodexBElUmbralParaDosEnterosPositivos.positivos
#print axioms CodexBElUmbralParaDosEnterosPositivos.justo
#print axioms CodexBElUmbralParaDosEnterosPositivos.primera
