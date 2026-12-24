import CodexBLaAlarmaEnElMapaOriginal
import CodexBElPrecioLogaritmicoEnCadaClase

/- Codex B · R430. Se puede fijar un viajero que llega a uno en la segunda subfamilia. La primera alcanza la igualdad a fechas y profundidades arbitrarias. -/
namespace CodexBElUmbralSeAlcanzaEnTodasPartes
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
open CodexBLaAlarmaEnElMapaOriginal (original)
open CodexBElPrecioLogaritmicoEnCadaClase (en_uno precio)
open CodexBEncuentroDieciseis (grande)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2750000

theorem proxima (g : LlegaA1 y) (b N : ℕ) : ∃ m, N<m ∧ iterar (D b+m) y=1 := by
  rw [llega_a_1_iff,CodexBIdentidad.shortcut] at g
  obtain ⟨i,j,t⟩ := g
  have f : iterar (D b+(i+N+1)) y=1 ∨ iterar (D b+(i+N+1)) y=2 := by
    rw [show D b+(i+N+1) = i+(D b+N+1) by omega,sumar,t,←sumar]
    exact bucle _
  rcases f with h|h
  · exact ⟨_,by omega,h⟩
  exact ⟨i+N+1+1,by omega,by rw [←add_assoc,paso,h,T];decide⟩

theorem todas {a' b' h' : ℕ} (p : viajero a) (q : viajero a') (v : reducido a' b' h')
    (b h : ℕ) :
    ∃ y∈clase a' b' h', viajero y ∧ LlegaA1 y ∧
    ∀ B : ℕ, ∃ m, B<m ∧ ∀ N : ℕ, ∃ x∈clase a b h, ∃ k, viajero x ∧
      y<x ∧ N<x ∧ N≤k ∧ Engana (iterar (D b) x) (iterar (D b) y) m k ∧
      LeePrimera x y 0 (D b+m) (D b+m+k) ∧
      ¬LeeV x y 0 (D b+m) (D b+m+k+1) 4 := by
  obtain ⟨y,u,z,g,_⟩ := en_uno q v le_rfl
  refine ⟨y,u,z,g,fun B=>?_⟩
  obtain ⟨m,l,t⟩ := proxima g b B
  refine ⟨m,l,fun N=>?_⟩
  obtain ⟨x,c,k,w,r,s,f,e⟩ := original p (by omega) t h (N+y)
  exact ⟨x,c,k,w,by omega,by omega,by omega,f,e⟩

end CodexBElUmbralSeAlcanzaEnTodasPartes
#print axioms CodexBElUmbralSeAlcanzaEnTodasPartes.proxima
#print axioms CodexBElUmbralSeAlcanzaEnTodasPartes.todas
