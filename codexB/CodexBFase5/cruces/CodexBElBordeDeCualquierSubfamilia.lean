import CodexBLaUltimaLecturaQueEngana

/- Codex B · R428. Tras la cabecera forzada, todas las subfamilias alcanzan el umbral exacto de una falsa primera V. El segundo viajero se puede fijar antes que la precisión. -/
namespace CodexBElBordeDeCualquierSubfamilia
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
open CodexBLaUltimaLecturaQueEngana (Engana simula)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

theorem elige (l : 0<m) (z h N : ℕ) :
    ∃ n k, N<n ∧ N≤k ∧ Borde (z+3^(h+2)*n) m k ∧ 2^m∣z+3^(h+2)*n+1 := by
  obtain ⟨s,k,t,u,r,w⟩ :=
    CodexBElBordeEnTodasLasRachas.mueve l (z+1) h (N+z+3^(h+2)*N+1) m
  have v := Nat.le_mul_of_pos_left s (by positivity : 0<2^m)
  obtain ⟨n,e⟩ := (Nat.modEq_iff_dvd' (by omega : z+1≤2^m*s)).mp r
  have b : N<n := by
    by_contra! f
    have := Nat.mul_le_mul_left (3^(h+2)) f
    omega
  have f : z+3^(h+2)*n+1=2^m*s := by omega
  refine ⟨n,k,b,by omega,?_,⟨_,f⟩⟩
  unfold Borde
  rw [f,mul_left_comm,w]

theorem coloca (p : viajero a) (l : 0<m) (t : iterar m z=1) (b h N : ℕ) :
    ∃ x∈clase a b h, ∃ k, viajero x ∧ N<x ∧ N≤k ∧ Engana (iterar (D b) x) z m k := by
  obtain ⟨n,k,w,v,g,f⟩ := elige l (iterar (D b) a) (peso (D b) a+h) (N+z)
  have u : iterar (D b) (alza a b h n) = iterar (D b) a+3^(peso (D b) a+h+2)*n := by
    rw [(cabecera ..).1,Q,add_assoc]
    rfl
  refine ⟨alza a b h n,⟨n,rfl⟩,k,?_,?_,by omega,?_⟩
  · unfold viajero alza
    rw [Nat.add_mul_mod_self_left]
    exact p
  · have r := Nat.le_mul_of_pos_left n (by positivity : 0<2^b*3^h)
    unfold alza
    omega
  rw [u]
  have r := Nat.le_mul_of_pos_left n (by positivity : 0<3^(peso (D b) a+h+2))
  exact simula (by omega) g f t

end CodexBElBordeDeCualquierSubfamilia
#print axioms CodexBElBordeDeCualquierSubfamilia.elige
#print axioms CodexBElBordeDeCualquierSubfamilia.coloca
