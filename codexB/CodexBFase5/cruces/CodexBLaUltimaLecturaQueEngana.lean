import CodexBElBordeEnTodasLasRachas

/- Codex B · R427. A fecha común se puede imitar una primera V completa justo en la igualdad. La cifra siguiente muestra el error. -/
namespace CodexBLaUltimaLecturaQueEngana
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
open CodexBLaIgualdadEnElBorde (Borde borde)
open CodexBAlcanzaCadaViajero (clase apunta)
open CodexBElBordeEnTodasLasRachas (tritos ubica)
open CodexBCopiaSimultanea (D alza Q cabecera)
open CodexBCincoFechasDeAjuste (reducido)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

structure Engana (x y m k : ℕ) : Prop where
  frente : y<x
  umbral : Borde x m k
  derecha : iterar m y=1
  izquierda : iterar m x=2^k+1
  distintas : iterar m x≠iterar m y
  falsa : LeePrimera x y 0 m (m+k)
  falla : ¬LeeV x y 0 m (m+k+1) 4
  exacto : padicValNat 2 (Nat.dist (iterar m x) (iterar m y))=k

theorem ultima_impar (l : 2^(i+1)∣x+1) : bits x i=1 := by
  have e := (CodexBImpulsoDelUltimo.racha l le_rfl).2
  have f := Cota.tope i x
  rw [CodexBImparesDistintos.peso_uno] at e
  unfold bits
  omega

theorem ultima_par (t : iterar (i+1) y=1) : bits y i=0 := by
  rw [paso,T] at t
  unfold bits
  split at t <;> omega

theorem marca (u : 2^(i+1)∣x+1) (v : iterar (i+1) y=1) :
    ¬(3:ℤ)∣centro x y 0 (i+1) := by
  rw [centro,zero_add,pow_zero,one_mul]
  intro g
  have e := CodexBLosTritosLeenHaciaAtras.ultima x i
  have f := CodexBLosTritosLeenHaciaAtras.ultima y i
  rw [ultima_impar u] at e
  rw [ultima_par v] at f
  norm_num at e f
  have h : (3:ℤ)∣8^i := by
    obtain ⟨r,t⟩ := g
    exact ⟨tinta i y-tinta i x-r,by linear_combination f - e - t⟩
  have z := separa.symm.pow_right.dvd_of_dvd_mul_left (show (3:ℤ)∣8^i*1 by simpa using h)
  exact (by decide : ¬(3:ℤ)∣1) z

theorem simula (l : y<x) (g : Borde x m k) (u : 2^m∣x+1) (v : iterar m y=1) :
    Engana x y m k := by
  obtain ⟨s,e⟩ := u
  have h := CodexBPosicionDeLaMitad.final e
  have z : iterar m x=2^k+1 := by
    unfold Borde at g
    rw [e,mul_left_comm,←h] at g
    have := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^m) g
    omega
  have t : 0<2^k := by positivity
  refine ⟨l,g,v,z,by omega,?_,?_,?_⟩
  · have w : Disco x y 0 m k 4 :=
      (disco (by decide) (by decide)).mpr (by rw [zero_add,z,v];simp [Nat.ModEq])
    obtain ⟨A,a,b⟩ := w
    have f := CodexBElHuecoEnLaLecturaDeUnaUve.unico a b
    subst A
    rw [zero_add] at a
    refine ⟨_,a,b,?_⟩
    cases m with
    | zero => exact Or.inl rfl
    | succ n => exact Or.inr (marca ⟨_,e⟩ v)
  · rw [add_assoc]
    intro h
    have a : Disco x y 0 m (k+1) 4 := by unfold Disco;unfold LeeV at h;rw [zero_add] at h ⊢;exact h
    have w := (disco (by decide) (by decide)).mp a
    rw [zero_add,z,v,pow_succ] at w
    have := positivos (by omega) (by decide) (show 2^k+1≤2^(k+1) by rw [pow_succ];omega)
      (Nat.one_le_pow _ _ (by decide)) (by rw [pow_succ];exact w)
    omega
  rw [z,v,Nat.dist_comm,Nat.dist_eq_sub_of_le (by omega),Nat.add_sub_cancel]
  exact padicValNat.prime_pow k

end CodexBLaUltimaLecturaQueEngana
#print axioms CodexBLaUltimaLecturaQueEngana.ultima_impar
#print axioms CodexBLaUltimaLecturaQueEngana.ultima_par
#print axioms CodexBLaUltimaLecturaQueEngana.marca
#print axioms CodexBLaUltimaLecturaQueEngana.simula
